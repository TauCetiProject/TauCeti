/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Gluing broken Floer cylinders

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H_t` a Hamiltonian and `J_t(y)` a
family of endomorphisms, both of period one in `t`, and let `x` be a one-periodic orbit of
`X_{H_t}`. Let `u` and `v` be Floer cylinders of the datum `K = H_t dt`, solving

`F(w) = ∂s w + J_t(w) (∂t w - X_{H_t}(w)) = 0`

(`TauCeti.SymplecticForm.floerOperator`), whose loops converge to `x` in `C¹` at the rate
`e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`: a Floer trajectory broken once at `x`. Suppose
that the pair is regular: the realizations `D_u` and `D_v` of the linearized operators from
`W^{1,p}(ℝ × S¹, V)` to `Lᵖ(ℝ × S¹, V)`, `2 < p < ∞`, have bounded right inverses. This file
proves that the broken trajectory is a limit of actual solutions: for every large gluing parameter
`R` there is a solution of the Floer equation within `O(e^{-κ R})` in `W^{1,p}` of the pre-glued
map

`w_R(s, t) = x(t) + ρ(s) (u(s + R, t) - x(t)) + ρ(-s) (v(s - R, t) - x(t))`

(`TauCeti.Floer.preglue`).

The argument is the Newton iteration near an approximate solution,
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`, applied to `w_R`. Its inputs are
uniform in `R`:

* **a small defect**: `F(w_R)` is `O(e^{-κ R})` in `Lᵖ` (`TauCeti.SymplecticForm.`
  `exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`);
* **uniformly bounded right inverses**: `D_{w_R}` has a right inverse of norm at most
  `8 (‖Q_u‖ + ‖Q_v‖)`
  (`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`);
* **uniform coefficient bounds**: `J_t` is bounded, with a bounded, Lipschitz derivative in the
  target point, the zeroth-order term `-J_t X_{H_t}` has a bounded, Lipschitz derivative, and
  `∂t w_R` is bounded independently of `R` when `∂t u` and `∂t v` are bounded
  (`TauCeti.Floer.norm_fderiv_preglue_apply_le`).

The main results are:

* `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`: for every large
  `R` there is `ξ ∈ W^{1,p}` of norm at most `C e^{-κ R}` such that `w_R + ξ` solves the Floer
  equation weakly, with the weak derivatives of `ξ`;
* `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue`: if moreover the
  data are `C^ℓ`, `J_t` is an almost complex structure, and `u` and `v` have period one in `t`,
  then `w_R + ξ` is a `C^ℓ` cylinder solving the Floer equation, within `C e^{-κ R}` of `w_R` at
  every point;
* `TauCeti.SymplecticForm.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue`: the glued
  solutions are transversal. There is `r > 0`, independent of `R`, such that for every large `R`
  the derivative of the Floer section around `w_R`
  (`TauCeti.SymplecticForm.floerSection`) at every `y ∈ W^{1,p}` with `‖y‖ ≤ r` has a right
  inverse of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`, and the correction `ξ` lies in that ball. This is
  the persistence of right inverses of the derivative of the Floer section near the reference map,
  `TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerSection_of_mul_norm_le`, applied to the
  right inverses of `D_{w_R}`.
* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`: near `w_R` the
  Floer cylinders form a graph over the kernel of `D_{w_R}`, uniformly in `R`. There is `r > 0`,
  independent of `R`, such that for every large `R` and some right inverse `Q` of `D_{w_R}` of norm
  at most `8 (‖Q_u‖ + ‖Q_v‖)`, the weak solutions `w_R + ξ` with `‖ξ‖ ≤ r` are determined by their
  kernel components `ξ - Q (D_{w_R} ξ)`, with Lipschitz constant `2`, and every element of
  `ker D_{w_R}` of norm at most `r / 2` is the kernel component of one of them. This is
  `TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add` and
  `TauCeti.SymplecticForm.exists_norm_sub_le_ae_floer_add_and_sub_apply_eq` applied to `w_R`.
* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue`: the same for
  classical Floer cylinders. With `u` and `v` of period one in `t`, two differentiable Floer
  cylinders `u₁`, `u₂` of period one in `t` whose differences `u_i - w_R` have jets
  `ξ_i ∈ W^{1,p}` of norm at most `r`, with equal kernel components, are equal. Such cylinders are
  weak solutions `w_R + ξ_i` (`TauCeti.SymplecticForm.ae_floer_add_of_floerOperator_eq_zero`).
  When `u_i - w_R` is `C²`, for instance when `x`, `u`, `v` and `u_i` are `C²`
  (`TauCeti.Floer.contDiff_preglue`), pointwise bounds on the jets of `u_i - w_R`
  bound `‖ξ_i‖` (`TauCeti.SymplecticForm.exists_norm_le_ae_floer_add_of_floerOperator_eq_zero`).

The bounds on `J`, its derivative and the derivative of `-J X_H` are global in the target point,
since the Newton iteration evaluates the coefficients at every value of `w_R + ξ`; they hold, for
instance, for a constant `J` and a Hamiltonian whose vector field has a bounded, Lipschitz
derivative. The uniqueness of the zero in the range of a right inverse is the abstract
`TauCeti.eq_of_add_quasilinearSection_eq_zero`. The graph over
the kernel is the local part of the surjectivity of the gluing map: every Floer cylinder within
`r` of `w_R` in `W^{1,p}` is determined by its kernel component, and every one whose kernel
component has norm at most `r / 2` is reached by prescribing it. The a priori estimate placing
every solution close to the broken trajectory within `r` of some `w_R`, with kernel component of
norm at most `r / 2`, the identification of the kernel directions with the gluing parameter and
the translations, and the boundary of the one-dimensional moduli spaces are not treated here.

The inputs on the ends are exponential rates of `C¹` convergence to `x`;
`TauCeti.Floer.tendstoUniformly_ends_of_exp` turns them into the uniform convergence in `t` that
the linear estimates of `TauCeti.SymplecticForm` take.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.5
  and Chapter 10, on the Newton iteration near an approximate solution and on gluing.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace TauCeti.Floer

/-- Maps `u` and `v` that converge in `C¹` to a loop `x` with `t`-derivatives `L t`, at the rates
`C e^{-κ s}` as `s → +∞` and `C e^{κ s}` as `s → -∞` for `κ > 0`, converge uniformly in `t`,
together with their derivatives. These are the end hypotheses of the linear gluing estimates, such
as `TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`. -/
theorem tendstoUniformly_ends_of_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℝ → V} {L : ℝ → ℝ × ℝ →L[ℝ] V} {u v : ℝ × ℝ → V} {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t, ‖fderiv ℝ u (s, t) - L t‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t, ‖fderiv ℝ v (s, t) - L t‖ ≤ C * Real.exp (κ * s)) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atTop ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) L atTop ∧
      TendstoUniformly (fun s t ↦ v (s, t)) x atBot ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) L atBot :=
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hexp' := Real.tendsto_const_mul_exp_mul_atBot C hκ
  ⟨tendstoUniformly_of_eventually_norm_sub_le hexp hux,
    tendstoUniformly_of_eventually_norm_sub_le hexp hdux,
    tendstoUniformly_of_eventually_norm_sub_le hexp' hvx,
    tendstoUniformly_of_eventually_norm_sub_le hexp' hdvx⟩

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The zeroth-order term of the Floer operator of the cylindrical datum `K = H_t dt` is
`-J_t X_{H_t}`. -/
private theorem floerZerothOrder_cylindrical (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (z : ℝ × ℝ) (y : V) :
    ω.floerZerothOrder (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) z y =
      -J z.2 y (ω.hamiltonianVectorField (H z.2) y) := by
  simp [floerZerothOrder_def, hamiltonianVectorField_const]

/-- The zeroth-order term `-J_t X_{H_t}` of the cylindrical datum is jointly continuous. -/
private theorem continuous_uncurry_floerZerothOrder_cylindrical (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} (hJ : Continuous (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) :
    Continuous (uncurry (ω.floerZerothOrder (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2))) := by
  have hpt₂ : Continuous fun q : (ℝ × ℝ) × V ↦ (q.1.2, q.2) :=
    continuous_fst.snd.prodMk continuous_snd
  simp only [uncurry_def, floerZerothOrder_cylindrical]
  exact ((hJ.comp hpt₂).clm_apply
    ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous.comp hpt₂)).neg

/-- The derivatives `J'_t` of `J_t` and `G'_t` of `-J_t X_{H_t}` in the target point are jointly
continuous when `J` is `C¹` and `H` is `C²`. -/
private theorem continuous_uncurry_derivatives_cylindrical (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ → V → V →L[ℝ] V} (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y) :
    Continuous (uncurry J') ∧ Continuous (uncurry G') := by
  constructor
  · simpa only [uncurry_def, fun t y ↦ (hJ' t y).fderiv] using continuous_fderiv_slice_right hJ
  · simpa only [uncurry_def, fun t y ↦ (hG' t y).fderiv] using continuous_fderiv_slice_right
      (f := fun t y ↦ -J t y (ω.hamiltonianVectorField (H t) y))
      (hJ.clm_apply (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH)).neg

/-- The velocity `X_{H_t}(x(t))` of a one-periodic orbit of a one-periodic `C²` Hamiltonian is
bounded. -/
private theorem exists_forall_norm_hamiltonianVectorField_le (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} {x : ℝ → V} (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1) :
    ∃ Bx, 0 ≤ Bx ∧ ∀ t, ‖ω.hamiltonianVectorField (H t) (x t)‖ ≤ Bx := by
  have hper : Periodic (fun t ↦ ω.hamiltonianVectorField (H t) (x t)) 1 := fun t ↦ by
    simp only [hHp t, hxp t]
  obtain ⟨Bx, hBx⟩ := hper.exists_forall_norm_le one_ne_zero
    ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous.comp
      (continuous_id.prodMk (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)))
  exact ⟨Bx, (norm_nonneg _).trans (hBx 0), hBx⟩

/-- The hypotheses on the coefficients and on the reference map shared by the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add` and by the persistence of right
inverses `TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerSection_of_mul_norm_le`, for the
cylindrical datum `K = H_t dt` along the pre-glued maps `w_R`: the coefficients are jointly
continuous, `-J_t X_{H_t}` has derivative `G'_t`, the Hamiltonian vector fields are
differentiable, and `w_R` is measurable with `∂t w_R` bounded by some `B'` independent of `R`. -/
private theorem exists_floer_hypotheses_preglue (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V}
    {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {B : ℝ} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ → V → V →L[ℝ] V} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y) :
    ∃ B', 0 ≤ B' ∧ Continuous (uncurry fun z : ℝ × ℝ ↦ J z.2) ∧
      Continuous (uncurry (ω.floerZerothOrder (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2))) ∧
      Continuous (uncurry fun z : ℝ × ℝ ↦ J' z.2) ∧ Continuous (uncurry fun z : ℝ × ℝ ↦ G' z.2) ∧
      (∀ z y, HasFDerivAt (ω.floerZerothOrder (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) z)
        (G' z.2 y) y) ∧
      (∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField fun _ ↦ 0) y) ∧
      (∀ t y, DifferentiableAt ℝ (ω.hamiltonianVectorField (H t)) y) ∧
      ∀ R, AEStronglyMeasurable (preglue x u v R) stripMeasure ∧
        ∀ z, ‖fderiv ℝ (preglue x u v R) z (0, 1)‖ ≤ B' := by
  obtain ⟨Bx, hBx0, hBx⟩ := exists_forall_norm_hamiltonianVectorField_le ω hH hHp hx hxp
  have hpt₂ : Continuous fun q : (ℝ × ℝ) × V ↦ (q.1.2, q.2) :=
    continuous_fst.snd.prodMk continuous_snd
  obtain ⟨hJ'c, hG'c⟩ := continuous_uncurry_derivatives_cylindrical ω hJ hH hJ' hG'
  have hX1 := (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).differentiable one_ne_zero
  have hB : 0 ≤ B := (norm_nonneg _).trans (huB 0)
  refine ⟨2 * B + 3 * Bx, by positivity, hJ.continuous.comp hpt₂,
    continuous_uncurry_floerZerothOrder_cylindrical ω hJ.continuous hH, hJ'c.comp hpt₂,
    hG'c.comp hpt₂,
    fun z y ↦ by rw [funext (floerZerothOrder_cylindrical ω J H z)]; exact hG' z.2 y,
    fun y ↦ by simp [hamiltonianVectorField_const],
    fun t ↦ hX1.comp ((differentiable_const t).prodMk differentiable_id), fun R ↦ ⟨?_, fun z ↦
      norm_fderiv_preglue_apply_le (hx z.2) (hu.differentiable one_ne_zero _)
        (hv.differentiable one_ne_zero _) (hBx z.2) (huB _) (hvB _)⟩⟩
  exact (differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu.differentiable one_ne_zero)
    (hv.differentiable one_ne_zero)).continuous.aestronglyMeasurable

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weak Floer equation of the cylindrical datum `K = H_t dt` along `w + ξ`, written with the
zeroth-order term `-J_t X_{H_t}` and written with `X_{H_t}` inside the `t`-derivative term. -/
private theorem ae_floer_cylindrical_iff (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (w : ℝ × ℝ → V) (ξ : CylinderSobolev.W1p V p) :
    (∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) z
          (w z + continuousValue p ξ z) = 0) ↔
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (w z + continuousValue p ξ z)) = 0 := by
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  rw [floerZerothOrder_cylindrical, map_sub]
  constructor <;> intro h <;> rw [← h] <;> abel

/-- The uniformly bounded right inverses along the pre-glued map, for ends converging at an
exponential rate. -/
private theorem eventually_exists_rightInverse_preglue_of_exp (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) := by
  -- Uniform `C¹` convergence at the ends follows from the exponential rate.
  obtain ⟨hux', hdux', hvx', hdvx'⟩ := tendstoUniformly_ends_of_exp hκ hux hdux hvx hdvx
  exact ω.eventually_exists_rightInverse_floerSobolevOperator_preglue hJ hH hJp hHp hx hxp hu hv
    hux' hdux' hvx' hdvx' hQu hQv

/-- Uniformly in `R`, along the pre-glued map `w_R` of Floer trajectories converging at an
exponential rate: right inverses of `D_{w_R}` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, and a defect
`F(w_R)` in `Lᵖ` of norm `O(e^{-κ R})`. -/
private theorem exists_eventually_rightInverse_and_memLp_floerOperator_preglue
    (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∃ Cd : ℝ, ∀ᶠ R in atTop, (∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖)) ∧
      MemLp (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) (preglue x u v R)) p
        stripMeasure ∧
      (eLpNorm (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) (preglue x u v R))
        p stripMeasure).toReal ≤ Cd * Real.exp (-(κ * R)) := by
  obtain ⟨Cd, hCd⟩ :=
    ω.exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero hH
      hJ.continuous hx hκ hu.continuous hv.continuous
      (Eventually.of_forall fun _ _ _ ↦ hu.differentiable one_ne_zero _)
      (hux.mono fun _ h t _ ↦ h t) (hdux.mono fun _ h t _ ↦ h t)
      (Eventually.of_forall fun _ _ _ ↦ hv.differentiable one_ne_zero _)
      (hvx.mono fun _ h t _ ↦ h t) (hdvx.mono fun _ h t _ ↦ h t) huF hvF
  refine ⟨Cd, (eventually_exists_rightInverse_preglue_of_exp ω hJ hH hJp hHp hx hxp hu hv hκ hux
    hdux hvx hdvx hQu hQv).and hCd |>.mono fun R ⟨hQ, hF⟩ ↦ ⟨hQ, hF p Fact.out⟩⟩

/-- **Floer cylinders near a broken trajectory, weakly.** Let `2 < p < ∞`. Let `J` be a `C¹`
family of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an
orbit of `X_{H_t}` of period one. Let `u` and `v` be `C¹` solutions of the Floer equation of the
datum `K = H_t dt` on the strip `ℝ × [0, 1]` converging to `x` in `C¹` at the rate `e^{-κ |s|}`,
`u` as `s → +∞` and `v` as `s → -∞`, whose linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses, and whose
`t`-derivatives are bounded. Suppose that `J_t` is bounded, with derivative `J'_t` in the target
point bounded and Lipschitz, and that `-J_t X_{H_t}` has a derivative `G'_t` in the target point
that is bounded and Lipschitz, all uniformly in `t`. Then there is `C` such that for
every large `R` some `ξ ∈ W^{1,p}` of norm at most `C e^{-κ R}` makes `w_R + ξ`, with `w_R` the
pre-glued map, a weak solution of the Floer equation: with the continuous value of `ξ` and its weak
derivatives `ξ_s`, `ξ_t`, almost everywhere on the strip,
`∂s w_R + ξ_s + J_t(w_R + ξ) (∂t w_R + ξ_t - X_{H_t}(w_R + ξ)) = 0`. -/
theorem exists_eventually_exists_norm_le_ae_floer_preglue_add (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (preglue x u v R z + continuousValue p ξ z)
            (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
          0 := by
  -- Uniformly in `R`: right inverses of `D_{w_R}` bounded by `Q₀`, a defect `O(e^{-κ R})` in
  -- `Lᵖ`, and a bound `B'` on `∂t w_R`.
  obtain ⟨Cd, hCd⟩ := exists_eventually_rightInverse_and_memLp_floerOperator_preglue ω hJ hH hJp
    hHp hx hxp hu hv hκ hux hdux hvx hdvx huF hvF hQu hQv
  obtain ⟨B', hB', hJc, hGc, hJ'c, hG'c, hG, hKs, hKt, hw⟩ :=
    exists_floer_hypotheses_preglue ω hJ hH hHp hx hxp hu hv huB hvB hJ' hG'
  set Q₀ := 8 * (‖Qu‖ + ‖Qv‖)
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * B' + N)
  -- For large `R` the defect is small against these constants, and the Newton iteration applies.
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop (2 * Q₀ ^ 2 * Λ * Cd) hκ
  refine ⟨2 * Q₀ * Cd, ?_⟩
  filter_upwards [hCd, hexp.eventually_lt_const one_pos] with R ⟨⟨Q, hQR, hQn⟩, hF, hc⟩ hRs
  obtain ⟨ξ, -, hξn, hξ⟩ := exists_mem_range_norm_le_ae_floer_add (ω := ω) (J := fun z ↦ J z.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J' := fun z ↦ J' z.2) (G' := fun z ↦ G' z.2) hp
    hpt hJc hGc hJ'c hG'c (hw R).1 (hw R).2 (fun z y ↦ hJC z.2 y) (fun z y ↦ hJ' z.2 y)
    (fun z y ↦ hJ'K z.2 y) (fun z ↦ hJ'L z.2) hG (fun z y ↦ hG'K z.2 y) (fun z ↦ hG'L z.2)
    (fun _ ↦ hKs _) (fun z ↦ hKt z.2 _) hQR hF
    (calc _ ≤ 2 * Q₀ ^ 2 * Λ * (Cd * Real.exp (-(κ * R))) := by gcongr
      _ = 2 * Q₀ ^ 2 * Λ * Cd * Real.exp (-(κ * R)) := by ring
      _ < 1 := hRs)
  refine ⟨ξ, hξn.trans ?_, (ae_floer_cylindrical_iff ω J H _ ξ).1 hξ⟩
  calc _ ≤ 2 * Q₀ * (Cd * Real.exp (-(κ * R))) := by gcongr
    _ = _ := by ring

/-- **Gluing a broken Floer trajectory.** Let `2 < p < ∞` and `1 ≤ ℓ`. Let `J` be a `C^ℓ` family of
almost complex structures and `H` a `C^(ℓ+1)` Hamiltonian, both of period one in `t`, and let `x` be
an orbit of `X_{H_t}` of period one. Let `u` and `v` be `C^ℓ` cylinders, of period one in `t`,
solving the Floer equation of the datum `K = H_t dt`, converging to `x` in `C¹` at the rate
`e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`, whose linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses, and whose
`t`-derivatives are bounded. Under the coefficient bounds of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`, there is `C` such
that for every large `R` there is a `C^ℓ` cylinder of period one in `t` solving the Floer equation
everywhere, within `C e^{-κ R}` at every point of the pre-glued map `w_R`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ ℓ (uncurry J)) (hH : ContDiff ℝ (ℓ + 1) (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hJ2 : ∀ t y, J t y * J t y = -1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v)
    (hup : ∀ s t, u (s, t + 1) = u (s, t)) (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z = 0) ∧
      ∀ z, ‖w z - preglue x u v R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue_add hp hpt
    (hJ.of_le hℓ') (hH.of_le (WithTop.coe_le_coe.2 h2)) hJp hHp hx hxp (hu.of_le hℓ')
    (hv.of_le hℓ') hκ hux hdux hvx hdvx huF hvF hQu hQv huB hvB hJC hJ' hJ'K hJ'L hG' hG'K hG'L
  refine ⟨‖continuousValue (V := V) p‖ * C', hC'.mono fun R ⟨ξ, hξn, hξ⟩ ↦ ?_⟩
  -- The pre-glued map is `C^ℓ` and of period one in `t`, as `x`, `u` and `v` are.
  have hw : ContDiff ℝ ℓ (preglue x u v R) := contDiff_preglue
    ((ω.contDiff_of_hasDerivAt_hamiltonianVectorField hH hx).of_le le_self_add) hu hv
  have hwp (s t : ℝ) : preglue x u v R (s, t + 1) = preglue x u v R (s, t) :=
    periodic_preglue hxp (fun s t ↦ hup s t) (fun s t ↦ hvp s t) s t
  have hpt₂ : ContDiff ℝ ⊤ fun q : (ℝ × ℝ) × V ↦ (q.1.2, q.2) :=
    contDiff_fst.snd.prodMk contDiff_snd
  -- The coefficients on the plane and the weak equation, as the regularity lemmas take them.
  have hJz : ContDiff ℝ ℓ fun q : (ℝ × ℝ) × V ↦ J q.1.2 q.2 := hJ.comp (hpt₂.of_le le_top)
  have hHz : ContDiff ℝ (ℓ + 1) (uncurry fun z : ℝ × ℝ ↦ H z.2) :=
    hH.comp (contDiff_snd.prodMap contDiff_id)
  have hξ' : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
          ω.hamiltonianVectorField (fun _ ↦ 0) (preglue x u v R z + continuousValue p ξ z) +
        J z.2 (preglue x u v R z + continuousValue p ξ z)
          (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) = 0 :=
    hξ.mono fun z hz ↦ by simpa [hamiltonianVectorField_const] using hz
  -- Elliptic regularity: the weak solution `w_R + ξ` is a `C^ℓ` solution.
  refine ⟨fun z ↦ preglue x u v R z + continuousValue p ξ z,
    ω.contDiff_add_continuousValue_of_ae_floer hp hpt hℓ (Ks := fun _ _ ↦ 0) hJz contDiff_const hHz
      (fun _ t ↦ hJp t) (fun _ _ ↦ rfl) (fun _ t ↦ hHp t) hw hwp ξ
      (Eventually.of_forall fun z ↦ hJ2 z.2 _) hξ',
    fun s t ↦ by simp only [hwp, continuousValue_add_one hp hpt],
    ω.floerOperator_add_continuousValue_eq_zero_of_ae_floer hp hpt hℓ (Ks := fun _ _ ↦ 0) hJz
      contDiff_const hHz (fun _ t ↦ hJp t) (fun _ _ ↦ rfl) (fun _ t ↦ hHp t) hw hwp ξ
      (Eventually.of_forall fun z ↦ hJ2 z.2 _) hξ',
    fun z ↦ ?_⟩
  rw [add_sub_cancel_left]
  calc ‖continuousValue p ξ z‖ ≤ ‖continuousValue p ξ‖ := (continuousValue p ξ).norm_coe_le_norm z
    _ ≤ ‖continuousValue (V := V) p‖ * ‖ξ‖ := (continuousValue p).le_opNorm ξ
    _ ≤ ‖continuousValue (V := V) p‖ * (C' * Real.exp (-(κ * R))) := by gcongr
    _ = _ := by ring

/-- **The glued solutions are transversal.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`, there are constants
`C'` and `r > 0` such that for every large gluing parameter `R` the following hold, for the Floer
section `S_R` around the pre-glued map `w_R` (`TauCeti.SymplecticForm.floerSection`):

* at every `y ∈ W^{1,p}` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right inverse
  of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`, so it is onto;
* some `ξ ∈ W^{1,p}` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a weak solution of the
  Floer equation, as in
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`.

The weak solutions `w_R + y` near `w_R` are the zeros of `y ↦ F(w_R) + S_R(y)`
(`TauCeti.SymplecticForm.add_floerSection_eq_zero_iff`), whose derivative is that of `S_R`. So the
glued solution `w_R + ξ` is a transversal zero of this map, and so is every zero within `r` of `0`;
the radius `r` and the bound on the right inverses do not depend on `R`. Where the classical
`t`-derivative of `w_R + y` is essentially bounded, the derivative of `S_R` at `y` is the
linearized operator `D_{w_R + y}`
(`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerSobolevOperator`). -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : CylinderSobolev.W1p V p, ‖y‖ ≤ r →
        ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
          (fderiv ℝ (ω.floerSection (continuousValue p) (fun z ↦ J z.2) (fun _ _ ↦ 0)
              (fun z ↦ H z.2) (preglue x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 16 * (‖Qu‖ + ‖Qv‖)) ∧
      ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
            0 := by
  -- Uniformly in `R`: the glued zeros of norm `O(e^{-κ R})`, right inverses of `D_{w_R}` of norm
  -- at most `8 (‖Q_u‖ + ‖Q_v‖)`, and a bound `B'` on `∂t w_R`.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue_add hp hpt hJ hH hJp hHp
    hx hxp hu hv hκ hux hdux hvx hdvx huF hvF hQu hQv huB hvB hJC hJ' hJ'K hJ'L hG' hG'K hG'L
  have hQ := eventually_exists_rightInverse_preglue_of_exp ω hJ hH hJp hHp hx hxp hu hv hκ hux
    hdux hvx hdvx hQu hQv
  obtain ⟨B', hB', hJc, hGc, hJ'c, hG'c, hG, hKs, hKt, hw⟩ :=
    exists_floer_hypotheses_preglue ω hJ hH hHp hx hxp hu hv huB hvB hJ' hG'
  set S := ‖Qu‖ + ‖Qv‖
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * B' + N)
  set r := 1 / (16 * S * Λ + 1) with hr
  have hr0 : 0 < r := by positivity
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop C' hκ
  refine ⟨C', r, hr0, ?_⟩
  filter_upwards [hC', hQ, hexp.eventually (gt_mem_nhds hr0)] with R ⟨ξ, hξn, hξ⟩ ⟨Q, hQR, hQn⟩ hRr
  refine ⟨fun y hy ↦ ?_, ξ, hξn, hξn.trans hRr.le, hξ⟩
  -- `‖y‖ ≤ r` is small against `‖Q‖ ≤ 8 (‖Q_u‖ + ‖Q_v‖)` and the coefficient bounds.
  have hsmall : 2 * ‖Q‖ * Λ * ‖y‖ ≤ 1 := by
    calc 2 * ‖Q‖ * Λ * ‖y‖ ≤ 2 * (8 * S) * Λ * r := by gcongr
      _ = 16 * S * Λ / (16 * S * Λ + 1) := by rw [hr]; ring
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  -- The right inverse `Q` of `D_{w_R}` gives one of the derivative of the Floer section at `y`.
  obtain ⟨Q', hQ', hQ'n⟩ := exists_rightInverse_fderiv_floerSection_of_mul_norm_le (ω := ω)
    (J := fun z ↦ J z.2) (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J' := fun z ↦ J' z.2)
    (G' := fun z ↦ G' z.2) hp hpt hJc hGc hJ'c hG'c (hw R).1 (hw R).2 (fun z y ↦ hJC z.2 y)
    (fun z y ↦ hJ' z.2 y) (fun z y ↦ hJ'K z.2 y) (fun z ↦ hJ'L z.2) hG (fun z y ↦ hG'K z.2 y)
    (fun z ↦ hG'L z.2) (fun _ ↦ hKs _) (fun z ↦ hKt z.2 _) hQR hsmall
  exact ⟨Q', hQ', by linarith⟩

/-- **Near the pre-glued map, Floer cylinders form a graph over the kernel.** Under the hypotheses
of `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`, there is
`r > 0` such that for every large gluing parameter `R` the linearized operator `D_{w_R}` along the
pre-glued map `w_R` has a right inverse `Q` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)` for which the weak
solutions `w_R + ξ` of the Floer equation with `‖ξ‖ ≤ r` are parametrized by their kernel
components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. A solution in the range of `Q` has kernel component `0`, so
the solution with kernel component `0` is the glued solution of the Newton iteration with the right
inverse `Q`, as in `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`.
Every Floer cylinder within `r` of `w_R` in `W^{1,p}` whose kernel component has norm at most
`r / 2` is thus reached from the glued one by moving its kernel component in `ker D_{w_R}`: this is
the local form of the surjectivity of the gluing map. -/
theorem exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      (∀ ξ η : CylinderSobolev.W1p V p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
            0) →
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue p η z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p η z)) =
            0) →
        ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) (preglue x u v R) ξ)) -
          (η - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) (preglue x u v R) η))‖) ∧
      ∀ k : CylinderSobolev.W1p V p, ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (preglue x u v R) k = 0 → ‖k‖ ≤ r / 2 →
        ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ r ∧
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
              J z.2 (preglue x u v R z + continuousValue p ξ z)
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
              0) ∧
          ξ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) ξ) = k := by
  -- Uniformly in `R`: right inverses of `D_{w_R}` of norm at most `Q₀ = 8 (‖Q_u‖ + ‖Q_v‖)`, a
  -- defect `O(e^{-κ R})` in `Lᵖ`, and a bound `B'` on `∂t w_R`.
  obtain ⟨Cd, hCd⟩ := exists_eventually_rightInverse_and_memLp_floerOperator_preglue ω hJ hH hJp
    hHp hx hxp hu hv hκ hux hdux hvx hdvx huF hvF hQu hQv
  obtain ⟨B', hB', hJc, hGc, hJ'c, hG'c, hG, hKs, hKt, hw⟩ :=
    exists_floer_hypotheses_preglue ω hJ hH hHp hx hxp hu hv huB hvB hJ' hG'
  set Q₀ := 8 * (‖Qu‖ + ‖Qv‖)
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * B' + N)
  -- The radius `r` makes the contraction constant `‖Q‖ Λ r` at most `1 / 2`.
  set r := 1 / (2 * Q₀ * Λ + 1) with hr
  have hr0 : 0 < r := by positivity
  have hQ₀ : 2 * Q₀ * Λ * r ≤ 1 := by
    rw [hr, mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop (8 * Q₀ * Cd) hκ
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hCd, hexp.eventually (gt_mem_nhds hr0)] with R ⟨⟨Q, hQR, hQn⟩, hF, hc⟩ hRr
  have hQΛ : 2 * ‖Q‖ * Λ * r ≤ 1 := le_trans (by gcongr) hQ₀
  refine ⟨Q, hQR, hQn, fun ξ η hξ hη hξF hηF ↦ ?_, fun k hk hkr ↦ ?_⟩
  · -- Two solutions in the ball of radius `r` are compared through their kernel components.
    have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add (ω := ω) (J := fun z ↦ J z.2)
      (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J' := fun z ↦ J' z.2) (G' := fun z ↦ G' z.2) hp
      hpt hJc hGc hJ'c hG'c (hw R).1 (hw R).2 (fun z y ↦ hJC z.2 y) (fun z y ↦ hJ' z.2 y)
      (fun z y ↦ hJ'K z.2 y) (fun z ↦ hJ'L z.2) hG (fun z y ↦ hG'K z.2 y) (fun z ↦ hG'L z.2)
      (fun _ ↦ hKs _) (fun z ↦ hKt z.2 _) Q hξ hη ((ae_floer_cylindrical_iff ω J H _ ξ).2 hξF)
      ((ae_floer_cylindrical_iff ω J H _ η).2 hηF)
    nlinarith [norm_nonneg (ξ - η)]
  · -- The defect is small against `r`, so the kernel element `k` is attained.
    have hcr : 8 * ‖Q‖ * (eLpNorm (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0)
        (fun z ↦ H z.2) (preglue x u v R)) p stripMeasure).toReal ≤ r :=
      calc _ ≤ 8 * Q₀ * (Cd * Real.exp (-(κ * R))) := by gcongr
        _ = 8 * Q₀ * Cd * Real.exp (-(κ * R)) := by ring
        _ ≤ r := hRr.le
    obtain ⟨ξ, hξk, hξF, hξ⟩ := exists_norm_sub_le_ae_floer_add_and_sub_apply_eq (ω := ω)
      (J := fun z ↦ J z.2) (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J' := fun z ↦ J' z.2)
      (G' := fun z ↦ G' z.2) hp hpt hJc hGc hJ'c hG'c (hw R).1 (hw R).2 (fun z y ↦ hJC z.2 y)
      (fun z y ↦ hJ' z.2 y) (fun z y ↦ hJ'K z.2 y) (fun z ↦ hJ'L z.2) hG (fun z y ↦ hG'K z.2 y)
      (fun z ↦ hG'L z.2) (fun _ ↦ hKs _) (fun z ↦ hKt z.2 _) hQR hF hk hkr (κ := r / 2)
      (ρ := r / 2)
      (by linarith) (by nlinarith [norm_nonneg Q])
    refine ⟨ξ, ?_, (ae_floer_cylindrical_iff ω J H _ ξ).1 hξF, hξ⟩
    calc ‖ξ‖ = ‖(ξ - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ r := by linarith

/-- **Classical Floer cylinders near the pre-glued map are determined by their kernel components.**
Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`, with `u` and `v` of
period one in `t`, there is `r > 0` such that for every large gluing parameter `R` the linearized
operator `D_{w_R}` along the pre-glued map `w_R` has a right inverse `Q` of norm at most
`8 (‖Q_u‖ + ‖Q_v‖)` with the following property. Let `u₁` and `u₂` be differentiable cylinders of
period one in `t` solving the Floer equation of the datum `K = H_t dt` on the strip, and let
`ξ₁, ξ₂ ∈ W^{1,p}(ℝ × S¹, V)` have the jets of `u₁ - w_R` and `u₂ - w_R` almost everywhere, with
`‖ξ₁‖, ‖ξ₂‖ ≤ r`. If the kernel components `ξ_i - Q (D_{w_R} ξ_i) ∈ ker D_{w_R}` agree, then
`u₁ = u₂`. The radius `r` does not depend on `R`. When `u_i - w_R` is `C²`, for instance when `x`,
`u`, `v` and `u_i` are `C²` (`TauCeti.Floer.contDiff_preglue`), the elements `ξ_i`
exist, with norms controlled by pointwise bounds on the jets of `u_i - w_R`, by
`TauCeti.SymplecticForm.exists_norm_le_ae_floer_add_of_floerOperator_eq_zero`. -/
theorem exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∀ ⦃u₁ u₂ : ℝ × ℝ → V⦄ ⦃ξ₁ ξ₂ : CylinderSobolev.W1p V p⦄, Differentiable ℝ u₁ →
        Differentiable ℝ u₂ → (∀ s t, u₁ (s, t + 1) = u₁ (s, t)) →
        (∀ s t, u₂ (s, t + 1) = u₂ (s, t)) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
          ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u₁ z = 0) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
          ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u₂ z = 0) →
        (ξ₁ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₁ - preglue x u v R) →
        (ξ₂ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₂ - preglue x u v R) →
        ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
        ξ₁ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) ξ₁) =
          ξ₂ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) ξ₂) →
        u₁ = u₂ := by
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq hp hpt hJ hH hJp
      hHp hx hxp hu hv hκ hux hdux hvx hdvx huF hvF hQu hQv huB hvB hJC hJ' hJ'K hJ'L hG' hG'K
      hG'L
  -- The orbit is `C¹`, so the pre-glued maps are differentiable, and they have period one in `t`.
  have hx₁ : Differentiable ℝ x := (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    (hH.of_le one_le_two) hx).differentiable one_ne_zero
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with R ⟨Q, hQR, hQn, hinj, _⟩
  refine ⟨Q, hQR, hQn, fun u₁ u₂ ξ₁ ξ₂ hu₁ hu₂ hp₁ hp₂ hF₁ hF₂ hξ₁ hξ₂ hr₁ hr₂ hk ↦ ?_⟩
  have hw : Differentiable ℝ (preglue x u v R) :=
    differentiable_preglue hx₁ (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero)
  have hwp (s t : ℝ) : preglue x u v R (s, t + 1) = preglue x u v R (s, t) :=
    periodic_preglue hxp hup hvp s t
  -- Both are weak solutions `w_R + ξ_i`, in the form of the gluing theorem.
  have hweak {u' : ℝ × ℝ → V} {ξ : CylinderSobolev.W1p V p} (hu' : Differentiable ℝ u')
      (hp' : ∀ s t, u' (s, t + 1) = u' (s, t))
      (hF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
        ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u' z = 0)
      (hξ : (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u' - preglue x u v R)) :
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (preglue x u v R z + continuousValue p ξ z)
            (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
          0 := by
    filter_upwards [ae_floer_add_of_floerOperator_eq_zero ω hp hpt hw hu' hwp hp' hF hξ] with z hz
    simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using hz
  -- The injectivity estimate bounds `‖ξ₁ - ξ₂‖` by `2 * ‖k - k‖ = 0`.
  have h : ξ₁ = ξ₂ := by
    have hle := hinj ξ₁ ξ₂ hr₁ hr₂ (hweak hu₁ hp₁ hF₁ hξ₁) (hweak hu₂ hp₂ hF₂ hξ₂)
    simp only [hk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  -- Equal elements of `W^{1,p}` have equal continuous representatives `u_i - w_R`.
  have hcv {u' : ℝ × ℝ → V} {ξ : CylinderSobolev.W1p V p} (hu' : Differentiable ℝ u')
      (hp' : ∀ s t, u' (s, t + 1) = u' (s, t))
      (hξ : (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u' - preglue x u v R)) :
      ⇑(continuousValue p ξ) = u' - preglue x u v R :=
    coe_continuousValue_eq_of_ae_eq_jet hp hpt (hu'.continuous.sub hw.continuous)
      (fun s t ↦ by simp only [Pi.sub_apply, hp', hwp]) ξ hξ
  have := (hcv hu₁ hp₁ hξ₁).symm.trans (h ▸ hcv hu₂ hp₂ hξ₂)
  exact sub_left_injective this

end TauCeti.SymplecticForm
