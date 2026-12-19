/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Gluing Floer strips broken at a chord

Let `(V, ω)` be a finite-dimensional symplectic vector space, `F₀` and `F₁` two subspaces of `V`,
such as two linear Lagrangians, `H_t` a Hamiltonian and `J_t(y)` a family of endomorphisms, with
no periodicity in `t`, and let `x` be a chord of `X_{H_t}`, a solution of `x' = X_{H_t}(x)`. Let
`u` and `v` be Floer strips of the datum `K = H_t dt` on `ℝ × [0, 1]`, with `u` converging to `x`
as `s → +∞` and `v` converging to `x` as `s → -∞`, exponentially in `C¹` and uniformly in
`t ∈ [0, 1]`, and suppose that the realizations
`D_u`, `D_v : W^{1,q}_F(ℝ × [0, 1], V) → L^q(ℝ × [0, 1], V)` of their linearized operators on the
sections with boundary values in `F₀` and `F₁` are onto, with bounded right inverses `Q_u` and
`Q_v`, for an exponent `2 < q < ∞`. This file proves that for every large gluing parameter `R` the
pre-glued map `w_R = TauCeti.Floer.preglue x u v R` is corrected to a weak solution `w_R + ξ_R` of
the Floer equation by a section `ξ_R ∈ W^{1,q}_F` of norm `O(e^{-κ R})`, which is unique in a ball
of radius independent of `R` in the range of a right inverse of `D_{w_R}`
(`TauCeti.SymplecticForm.`
`exists_eventually_exists_mem_range_ae_floer_preglue_add_continuousValueIccExtend`).
When `x`, `u` and `v` take their values in `F₀` at `t = 0` and in `F₁` at `t = 1`, so does `w_R`
(`TauCeti.Floer.preglue_mem`), and with it the glued strip `w_R + ξ_R`, since the continuous
representative of `ξ_R` does too (`TauCeti.StripSobolev.continuousValueIccExtend_apply_zero_mem`,
`TauCeti.StripSobolev.continuousValueIccExtend_apply_one_mem`).

It is the strip counterpart of the gluing of Floer cylinders broken at an orbit
(`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`), and follows the
same three steps, each uniform in `R`:

* **The linear estimate.** For every `ε > 0` and every large `R`, the realization of `D_{w_R}` on
  `W^{1,q}_F` is within `ε` in operator norm of the first-order operator of the glued coefficient
  field `TauCeti.gluedCoeff` of `D_u` and `D_v`
  (`TauCeti.SymplecticForm.eventually_norm_floerStripSobolevOperator_preglue_sub_le`), since the
  coefficient fields are within `ε` of each other at every point of the strip
  (`TauCeti.SymplecticForm.eventually_forall_mem_norm_floerJetCoeff_preglue_sub_le`). The linear
  gluing estimate on the strip
  (`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_jetOperator_gluedCoeff`) gives the
  glued operator right inverses of norm at most `4 (‖Q_u‖ + ‖Q_v‖)`, and a Neumann series turns them
  into right inverses of `D_{w_R}` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`
  (`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerStripSobolevOperator_preglue`).
  This holds for every exponent `1 ≤ q`.
* **The error.** The Floer operator of `w_R` vanishes off the neck and has `L^q` norm `O(e^{-κ R})`
  (`TauCeti.SymplecticForm.`
  `exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`).
* **The Newton iteration** on the strip
  (`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add_continuousValueIccExtend`), with
  local uniqueness from the Lipschitz dependence of solutions on their kernel components
  (`TauCeti.SymplecticForm.`
  `one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_continuousValueIccExtend`). Its quadratic
  constant involves a bound on `∂t w_R`, which is uniform in `R` when `∂t u`, `∂t v` and `x'` are
  bounded, since in the `t`-direction the cutoff of the pre-gluing is constant
  (`TauCeti.Floer.norm_fderiv_preglue_apply_le`).

No periodicity in `t` enters: the coefficients only need to be close at the times `t ∈ [0, 1]` of
the strip, a compact set on which the continuity of the coefficients in the jet is uniform.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. 28 (1988),
  513–547, on gluing holomorphic strips with Lagrangian boundary conditions.
* D. Auroux, *A beginner's introduction to Fukaya categories*, in *Contact and Symplectic
  Topology*, Bolyai Soc. Math. Stud. 26 (2014), §1.2, on Floer strips with Lagrangian boundary.
-/

public section

open Filter Set Function MeasureTheory Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer
open StripSobolev (stripMeasure W1p continuousValueIccExtend)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {F₀ F₁ : Submodule ℝ V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-! ### Uniformly bounded right inverses along the pre-glued strip -/

variable (F₀ F₁) in
/-- **The linearized operator along the pre-glued strip is close to the glued operator.** Let `J`
be a `C¹` family of endomorphisms, `H` a `C²` Hamiltonian and `x` an orbit of `X_{H_t}`. Let `u`
and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t ∈ [0, 1]`, as `s → +∞` and as
`s → -∞` respectively. Then for every `ε > 0` and every large `R`, the realization
`W^{1,q}_F(ℝ × [0, 1], V) → L^q(ℝ × [0, 1], V)` of the linearized operator along the pre-glued map
`w_R`, on the sections with boundary values in `F₀` and `F₁` and for any exponent `1 ≤ q`, is
within `ε` in operator norm of the realization of the first-order operator of the glued
coefficient field `TauCeti.gluedCoeff` of the linearized operators along `u` and `v`. -/
theorem eventually_norm_floerStripSobolevOperator_preglue_sub_le (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop (Icc 0 1))
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot (Icc 0 1))
    (hdvx : TendstoUniformlyOn (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      ‖ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R) -
        (jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
          (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v))
          R))).comp (W1p F₀ F₁ q).subtypeL‖ ≤ ε := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le one_le_two) hx
  filter_upwards [ω.eventually_forall_mem_norm_floerJetCoeff_preglue_sub_le hJ hH hx
    (.of_forall fun _ _ _ ↦ hu.differentiable one_ne_zero _) hux hdux
    (.of_forall fun _ _ _ ↦ hv.differentiable one_ne_zero _) hvx hdvx hε] with R hR
  -- The operators differ by at most the essential supremum of the difference of the coefficients,
  -- which is at most `ε` on the strip.
  rw [floerStripSobolevOperator_def, ← ContinuousLinearMap.sub_comp]
  refine (opNorm_comp_le _ _).trans ?_
  calc _ ≤ ε * 1 := mul_le_mul (norm_jetOperator_sub_le_of_ae_norm_sub_le
          ((continuous_floerJetCoeff_snd ω hJ hH
            (contDiff_preglue hx₁ hu hv)).aestronglyMeasurable.sub
            (StripSobolev.aestronglyMeasurable_uncurry_gluedCoeff
              (continuous_floerJetCoeff_snd ω hJ hH hu).aestronglyMeasurable
              (continuous_floerJetCoeff_snd ω hJ hH hv).aestronglyMeasurable R))
          hε.le (ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc) hR))
        (Submodule.norm_subtypeL_le _) (by positivity) hε.le
    _ = ε := mul_one ε

/-- **Uniformly bounded right inverses along the pre-glued strip.** Let `J` be a `C¹` family of
endomorphisms, `H` a `C²` Hamiltonian and `x` an orbit of `X_{H_t}`, a chord when read on
`[0, 1]`. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t ∈ [0, 1]`, as
`s → +∞` and as `s → -∞` respectively. Suppose that the realizations of the linearized operators
`D_u` and `D_v` of the datum `K = H_t dt`, from the Sobolev space `W^{1,q}_F(ℝ × [0, 1], V)` of
sections with boundary values in `F₀` and `F₁` to `L^q(ℝ × [0, 1], V)` for an exponent `1 ≤ q`,
have bounded linear right inverses `Q_u` and `Q_v`, as they do when `u` and `v` are regular Floer
strips. Then for every large gluing parameter `R`, the realization of the linearized operator
`D_{w_R}` along the pre-glued map `w_R` has a bounded linear right inverse of norm at most
`8 (‖Q_u‖ + ‖Q_v‖)`, independent of `R`. -/
theorem eventually_exists_rightInverse_floerStripSobolevOperator_preglue (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop (Icc 0 1))
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot (Icc 0 1))
    (hdvx : TendstoUniformlyOn (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot (Icc 0 1))
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p F₀ F₁ q}
    (hQu : (ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p F₀ F₁ q,
      (ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) := by
  -- If `L^q` is trivial, so is every operator into it.
  rcases subsingleton_or_nontrivial (Lp V q stripMeasure) with hL | hL
  · exact Eventually.of_forall fun R ↦ ⟨0, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
      (norm_zero (E := Lp V q stripMeasure →L[ℝ] W1p F₀ F₁ q)).trans_le (by positivity)⟩
  -- The operators of the glued coefficient fields have right inverses bounded by `4 K`.
  obtain ⟨R₀, hR₀⟩ := StripSobolev.exists_forall_ge_exists_rightInverse_jetOperator_gluedCoeff
    (memLp_floerJetCoeff_of_floerStripSobolevOperator_comp_eq_id (p := q) hQu)
    (memLp_floerJetCoeff_of_floerStripSobolevOperator_comp_eq_id (p := q) hQv)
    (ω.tendstoUniformlyOn_curry_floerJetCoeff hJ hH hx hux hdux)
    (ω.tendstoUniformlyOn_curry_floerJetCoeff hJ hH hx hvx hdvx)
    (by rw [← floerStripSobolevOperator_def ω q F₀ F₁]; exact hQu)
    (by rw [← floerStripSobolevOperator_def ω q F₀ F₁]; exact hQv)
  obtain ⟨K, hK⟩ : ∃ K, K = ‖Qu‖ + ‖Qv‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  filter_upwards [eventually_ge_atTop R₀,
    ω.eventually_norm_floerStripSobolevOperator_preglue_sub_le F₀ F₁ (q := q) hJ hH hx hu hv hux
      hdux hvx hdvx (by positivity : 0 < 1 / (8 * (K + 1)))] with R hR hS
  obtain ⟨Q, hQ, hQn⟩ := hR₀ R hR
  rw [← hK] at hQn
  -- `D_{w_R}` is within `1 / (8 (K + 1))` of the glued operator, and a Neumann series corrects `Q`.
  obtain ⟨Q', hQ', hQ'n⟩ := exists_rightInverse_of_norm_sub_mul_le_half hQ _ (by
    calc _ ≤ 1 / (8 * (K + 1)) * (4 * K) := mul_le_mul hS hQn (opNorm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith)
  exact ⟨Q', hQ', hK ▸ hQ'n.trans (by linarith)⟩

/-! ### The gluing theorem -/

/-- The data `(J_t, 0, H_t)` of the datum `K = H_t dt`, for a `C¹` family `J` and a `C²`
Hamiltonian `H`, have the regularity the Newton iteration asks of Floer data: `J` and the
zeroth-order term `G` are continuous and differentiable in the target point, with continuous
derivatives, and the Hamiltonian vector fields are differentiable. -/
private theorem floerData_of_contDiff (ω : SymplecticForm V) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) :
    (∀ (z : ℝ × ℝ) y, HasFDerivAt (J z.2) (fderiv ℝ (J z.2) y) y) ∧
    (∀ z y, HasFDerivAt (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y) y) ∧
    (Continuous (uncurry fun z : ℝ × ℝ ↦ J z.2) ∧
      Continuous (uncurry (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2))) ∧
      Continuous (uncurry fun (z : ℝ × ℝ) y ↦ fderiv ℝ (J z.2) y) ∧
      Continuous (uncurry fun z y ↦
        fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y)) ∧
    ∀ (z : ℝ × ℝ) y, DifferentiableAt ℝ (ω.hamiltonianVectorField fun _ : V ↦ (0 : ℝ)) y ∧
      DifferentiableAt ℝ (ω.hamiltonianVectorField (H z.2)) y := by
  have hpt {n : WithTop ℕ∞} : ContDiff ℝ n fun q : (ℝ × ℝ) × V ↦ (q.1.2, q.2) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have hJz : ContDiff ℝ 1 (uncurry fun z : ℝ × ℝ ↦ J z.2) := hJ.comp hpt
  set G := ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
  have hGz : ContDiff ℝ 1 (uncurry G) :=
    ω.contDiff_uncurry_floerZerothOrder hJz contDiff_const (hH.comp hpt)
  have hJd (z : ℝ × ℝ) (y : V) : HasFDerivAt (J z.2) (fderiv ℝ (J z.2) y) y :=
    (hJz.contDiffAt.uncurry_left.differentiableAt one_ne_zero).hasFDerivAt
  have hGd (z : ℝ × ℝ) (y : V) : HasFDerivAt (G z) (fderiv ℝ (G z) y) y :=
    (hGz.contDiffAt.uncurry_left.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hJd, hGd,
    ω.continuous_uncurry_floerData_and_differentiableAt_hamiltonianVectorField_of_contDiff (ℓ := 1)
      le_rfl hJz contDiff_const ((hH.of_le (by norm_num)).comp hpt) hJd hGd⟩

/-- **The Newton correction of an approximate strip for the datum `K = H_t dt`.** Under the bounds
on `J`, `∂_y J` and `∂_y G` of `TauCeti.SymplecticForm.`
`exists_eventually_exists_mem_range_ae_floer_preglue_add_continuousValueIccExtend`, let `w` be
a continuous map with `∂t w` bounded by `B'`, let `Q` be a right inverse of `D_w` on `W^{1,q}_F`
of norm at most `A`, and let the Floer operator of `w` lie in `L^q` with norm at most `δ`. If
`2 A² Λ δ < 1`, `A Λ r < 1` and `2 A δ ≤ r`, where `Λ ≥ ‖e‖ (2 K + M B' + N)`, then there is a
section `ξ` in the range of `Q`, of norm at most `2 A δ`, which is the unique `η` in the range
of `Q` with `‖η‖ ≤ r` for which `w + η` is a weak solution of the Floer equation. -/
private theorem exists_mem_range_ae_floer_add_continuousValueIccExtend_iff (ω : SymplecticForm V)
    (hq : 2 < q) (hqt : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ} {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀)
    (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K) (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    {w : ℝ × ℝ → V} (hw : Continuous w) {B' : ℝ} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B')
    {Q : Lp V q stripMeasure →L[ℝ] W1p F₀ F₁ q}
    (hQ : (ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w) q stripMeasure)
    {A δ Λ r : ℝ} (hQA : ‖Q‖ ≤ A)
    (hFδ : (eLpNorm (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w) q
      stripMeasure).toReal ≤ δ)
    (hΛ : ‖continuousValueIccExtend F₀ F₁ q‖ * (2 * K + M * B' + N) ≤ Λ)
    (hδ : 2 * A ^ 2 * Λ * δ < 1) (hr : A * Λ * r < 1) (hδr : 2 * A * δ ≤ r) :
    ∃ ξ ∈ range Q, ‖ξ‖ ≤ 2 * A * δ ∧ ∀ η ∈ range Q, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
        J z.2 (w z + continuousValueIccExtend F₀ F₁ q η z) (fderiv ℝ w z (0, 1) +
          ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H z.2) (w z + continuousValueIccExtend F₀ F₁ q η z)) = 0) ↔
        η = ξ) := by
  set G := ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
  set D := ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w
  set Λ' := ‖continuousValueIccExtend F₀ F₁ q‖ * (2 * K + M * B' + N)
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := floerData_of_contDiff ω hJ hH
  have hA : 0 ≤ A := (norm_nonneg Q).trans hQA
  have hB' : 0 ≤ B' := (norm_nonneg _).trans (hwB 0)
  have hΛ'0 : 0 ≤ Λ' := by positivity
  have hF0 : 0 ≤ (eLpNorm (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w) q
      stripMeasure).toReal := ENNReal.toReal_nonneg
  have hQA2 : 2 * ‖Q‖ ≤ 2 * A := by linarith
  have hsmall : 2 * ‖Q‖ ^ 2 * Λ' * (eLpNorm (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) w) q stripMeasure).toReal ≤ 2 * A ^ 2 * Λ * δ := by
    have h₂ : 2 * ‖Q‖ ^ 2 ≤ 2 * A ^ 2 := by nlinarith [norm_nonneg Q]
    exact mul_le_mul (mul_le_mul h₂ hΛ hΛ'0 (by positivity)) hFδ hF0
      (mul_nonneg (by positivity) (hΛ'0.trans hΛ))
  -- The Newton iteration around `w` has a solution of norm at most `2 ‖Q‖ ‖F(w)‖ ≤ 2 A δ`.
  obtain ⟨ξ, hξQ, hξn, hξF⟩ := exists_mem_range_norm_le_ae_floer_add_continuousValueIccExtend
    (J' := fun z y ↦ fderiv ℝ (J z.2) y) (G' := fun z y ↦ fderiv ℝ (G z) y) hq hqt hJc hGc hJ'c
    hG'c hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y) hJd (fun z y ↦ hJ'K z.2 y)
    (fun z ↦ hJ'L z.2) hGd hG'K hG'L (fun z ↦ (hX z (w z)).1) (fun z ↦ (hX z (w z)).2) hQ hF
    (hsmall.trans_lt hδ)
  have hξ : ‖ξ‖ ≤ 2 * A * δ := hξn.trans (mul_le_mul hQA2 hFδ hF0 (by linarith))
  have hr0 : 0 ≤ r := (norm_nonneg ξ).trans (hξ.trans hδr)
  -- An element of the range of `Q` is its own image under `Q ∘ D`.
  have hrange {η : W1p F₀ F₁ q} (hη : η ∈ range Q) : η - Q (D η) = 0 := by
    obtain ⟨a, rfl⟩ := hη
    rw [show D (Q a) = a from DFunLike.congr_fun hQ a, sub_self]
  -- The weak Floer equation with `G` is the one with the Hamiltonian vector field of `H`.
  have hform (η : W1p F₀ F₁ q) := ae_floer_add_iff (ω := ω) (J := fun p ↦ J p.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun p ↦ H p.2) (w := w) (e := continuousValueIccExtend F₀ F₁ q) η
  simp only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hform
  refine ⟨ξ, hξQ, hξ, fun η hηQ hηr ↦ ⟨fun hη ↦ ?_, ?_⟩⟩
  · -- Two solutions in the `r`-ball with the same (zero) kernel component coincide.
    have hlip := one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add_continuousValueIccExtend
      (J' := fun z y ↦ fderiv ℝ (J z.2) y) (G' := fun z y ↦ fderiv ℝ (G z) y) hq hqt hJc hGc hJ'c
      hG'c hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y) hJd (fun z y ↦ hJ'K z.2 y)
      (fun z ↦ hJ'L z.2) hGd hG'K hG'L (fun z ↦ (hX z (w z)).1) (fun z ↦ (hX z (w z)).2) Q hηr
      (hξ.trans hδr) ((hform η).2 hη) hξF
    rw [hrange hηQ, hrange hξQ, sub_self, norm_zero] at hlip
    have hpos : 0 < 1 - ‖Q‖ * Λ' * r :=
      sub_pos.2 ((mul_le_mul_of_nonneg_right (mul_le_mul hQA hΛ hΛ'0 hA) hr0).trans_lt hr)
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
      (nonpos_of_mul_nonpos_right hlip hpos) (norm_nonneg _)))
  · rintro rfl
    exact (hform _).1 hξF

/-- **Gluing two Floer strips broken at a chord.** Let `2 < q < ∞` and let `F₀`, `F₁` be subspaces
of `V`. Let `J` be a `C¹` family of endomorphisms and `H` a `C²` Hamiltonian, with `J`, its
derivative `∂_y J` and the derivative `∂_y G` of the zeroth-order term `G = -J X_H` of the Floer
operator of the datum `K = H_t dt` bounded, and `∂_y J` and `∂_y G` Lipschitz in `y`, uniformly in
the other variables. Let `x` be an orbit of `X_{H_t}` with `‖x'‖ ≤ B`, and let `u` and `v` be `C¹`
solutions of the Floer equation on the strip `ℝ × [0, 1]` with `t`-derivatives bounded by `B`,
converging to `x` in `C¹` as `s → +∞` and as `s → -∞` respectively, exponentially at the rate
`κ > 0`, uniformly in `t ∈ [0, 1]`. Suppose that the realizations of `D_u` and `D_v` on the Sobolev
space `W^{1,q}_F(ℝ × [0, 1], V)` of sections with boundary values in `F₀` and `F₁` have bounded
right inverses `Q_u` and `Q_v`.

Then there are constants `C'` and `r > 0` such that for every large gluing parameter `R` the
realization of `D_{w_R}` on `W^{1,q}_F` along the pre-glued map `w_R` has a right inverse `Q` of
norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, and a section `ξ` in the range of `Q` with `‖ξ‖ ≤ C' e^{-κ R}`
and `‖ξ‖ ≤ r` is the unique `η` in the range of `Q` with `‖η‖ ≤ r` for which `w_R + η` solves the
Floer equation `∂s u + J_t(u) (∂t u - X_{H_t}(u)) = 0` almost everywhere on the strip, with
`u = w_R + η` read through the continuous representative of `η` and its derivatives
`∂ w_R + η_s`, `∂ w_R + η_t` through the weak derivatives of `η`. -/
theorem exists_eventually_exists_mem_range_ae_floer_preglue_add_continuousValueIccExtend
    (ω : SymplecticForm V) (hq : 2 < q) (hqt : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ} {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀)
    (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K) (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {B C κ : ℝ} (hκ : 0 < κ)
    (hxB : ∀ t, ‖ω.hamiltonianVectorField (H t) (x t)‖ ≤ B)
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p F₀ F₁ q}
    (hQu : (ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p F₀ F₁ q,
      (ω.floerStripSobolevOperator q F₀ F₁ (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
        ∃ ξ ∈ range Q, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
          ∀ η ∈ range Q, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
              J z.2 (preglue x u v R z + continuousValueIccExtend F₀ F₁ q η z)
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H z.2)
                    (preglue x u v R z + continuousValueIccExtend F₀ F₁ q η z)) = 0) ↔ η = ξ) := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le one_le_two) hx
  -- The exponential rates give uniform `C¹` convergence at the ends, for `t ∈ [0, 1]`.
  obtain ⟨hux, hdux, hvx, hdvx⟩ := tendstoUniformlyOn_ends_of_exp hκ hue hdue hve hdve
  -- The uniform constants: the bound on `∂t w_R`, the error and the quadratic estimate.
  have hB' (R : ℝ) (z : ℝ × ℝ) : ‖fderiv ℝ (preglue x u v R) z (0, 1)‖ ≤ 2 * B + 3 * B :=
    norm_fderiv_preglue_apply_le (hx z.2) (hu.differentiable one_ne_zero _)
      (hv.differentiable one_ne_zero _) (hxB z.2) (huB _) (hvB _)
  obtain ⟨C'', hC''⟩ :=
    ω.exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero hH
      hJ.continuous hx hκ hu.continuous hv.continuous
      (Eventually.of_forall fun _ _ _ ↦ hu.differentiable one_ne_zero _) hue hdue
      (Eventually.of_forall fun _ _ _ ↦ hv.differentiable one_ne_zero _) hve hdve huF hvF
  set S := ‖Qu‖ + ‖Qv‖
  set Λ := ‖continuousValueIccExtend F₀ F₁ q‖ * (2 * K + M * (2 * B + 3 * B) + N)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (huB 0)
  set r := 1 / (8 * S * Λ + 1) with hr
  have hr₁ : 8 * S * Λ * r < 1 := by
    rw [hr, mul_one_div, div_lt_one (by positivity)]
    linarith
  -- The error `C'' e^{-κ R}` eventually satisfies the smallness conditions of the Newton step.
  have hT : Tendsto (fun R ↦ Real.exp (-(κ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  have h₁ := hT.const_mul (2 * (8 * S) ^ 2 * Λ * C'')
  have h₂ := hT.const_mul (2 * (8 * S) * C'')
  rw [mul_zero] at h₁ h₂
  refine ⟨2 * (8 * S) * C'', r, by positivity, ?_⟩
  filter_upwards [ω.eventually_exists_rightInverse_floerStripSobolevOperator_preglue hJ hH hx hu hv
    hux hdux hvx hdvx hQu hQv, hC'', h₁.eventually (gt_mem_nhds one_pos),
    h₂.eventually (gt_mem_nhds (by positivity : 0 < r))] with R ⟨Q, hQ, hQn⟩ hF hR₁ hR₂
  obtain ⟨hM, hMn⟩ := hF q Fact.out
  have hR₂' : 2 * (8 * S) * (C'' * Real.exp (-(κ * R))) ≤ r := by
    simpa only [mul_assoc] using hR₂.le
  obtain ⟨ξ, hξQ, hξ, hξη⟩ := exists_mem_range_ae_floer_add_continuousValueIccExtend_iff ω hq hqt
    hJ hH hJC hJ'K hJ'L hG'K hG'L (contDiff_preglue hx₁ hu hv).continuous (hB' R) hQ hM hQn hMn
    (Λ := Λ) le_rfl (by simpa only [mul_assoc] using hR₁) hr₁ hR₂'
  exact ⟨Q, hQ, hQn, ξ, hξQ, by simpa only [mul_assoc] using hξ, hξ.trans hR₂', hξη⟩

end TauCeti.SymplecticForm
