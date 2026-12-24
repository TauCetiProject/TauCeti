/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.NeckConstraint
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# The one-parameter family of Floer cylinders glued from a broken trajectory

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H_t` a Hamiltonian and `J_t(y)` a
family of endomorphisms, both of period one in `t`, and let `u` and `v` be Floer trajectories of
the datum `K = H_t dt` forming a trajectory broken once at a one-periodic orbit `x`. Suppose that
both are regular of index one, as the trajectories counted by the Floer differential. Along the
pre-glued map `w_R = TauCeti.Floer.preglue x u v R` the kernel of the linearized operator is then
two-dimensional, spanned by the glued translations of the two pieces
(`TauCeti.SymplecticForm.exists_eventually_ker_floerSobolevOperator_preglue_eq_span_pair`). So the
solutions near `w_R` form a two-parameter family, and this file normalizes them by one condition on
each side of the neck, which leaves one solution for each `R`.

Choose points `zu`, `zv` and functionals `lu`, `lv` on `V` with `lu (∂s u zu) ≠ 0` and
`lv (∂s v zv) ≠ 0`: the hyperplanes `lu = lu (u zu)` and `lv = lv (v zv)` are transverse to `u` at
`zu` and to `v` at `zv`. The pre-glued map meets them at `zu - (R, 0)` and `zv + (R, 0)`, and the
sections `ξ` for which `w_R + ξ` still does so are the kernel of the neck constraints
`TauCeti.CylinderSobolev.neckConstraint`
(`TauCeti.CylinderSobolev.neckConstraint_eq_zero_iff`).

* **Existence and uniqueness for each `R`.** For every large `R` there is exactly one `ξ_R` in this
  kernel, in a ball of `W^{1,q}` of radius independent of `R`, for which `w_R + ξ_R` solves the
  Floer equation, and `‖ξ_R‖ = O(e^{-κ R})`
  (`exists_eventually_exists_neckConstraint_eq_zero_ae_floer_preglue_add`, in the namespace
  `TauCeti.SymplecticForm`).
* **The end of the family is the broken trajectory.** As `R → ∞` the glued cylinders `w_R + ξ_R`,
  translated by `-R` and by `R`, converge locally uniformly to `u` and to `v`
  (`TauCeti.Floer.tendstoLocallyUniformly_preglue_add_continuousValue_sub` and
  `TauCeti.Floer.tendstoLocallyUniformly_preglue_add_continuousValue_add`).

That conversely every sequence of Floer cylinders converging to the broken trajectory lies in this
family, after translations tending to zero, is proved in
`TauCeti.Geometry.Symplectic.Floer.Gluing.Surjectivity`. The regularity of the family in `R`, and
whether different large `R` give cylinders that differ by more than a translation, are not
addressed here.

The proof is the Newton step of `TauCeti.Geometry.Symplectic.Floer.Gluing` for the right inverse of
`D_{w_R}` whose range is the kernel of the neck constraints. That right inverse is bounded
independently of `R`, since `D_{w_R}` together with the neck constraints is uniformly invertible
(`TauCeti.SymplecticForm.`
`exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing index-one trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
-/

public section

open Filter Set Function MeasureTheory Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet nontrivial_Lp_stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V}

/-- Along a Floer trajectory `w` for which `D_w` has a right inverse, `∂s w` is the continuous
representative of an element of the kernel of `D_w`. -/
private theorem exists_ker_continuousValue_eq_fderiv [Nontrivial V] (ω : SymplecticForm V)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (uncurry J)) {w : ℝ × ℝ → V} (hw : ContDiff ℝ 3 w)
    (hper : ∀ s t, w (s, t + 1) = w (s, t))
    (hF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z = 0)
    (hj : MemLp (jet fun z ↦ fderiv ℝ w z (1, 0)) q stripMeasure)
    {Q : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQ : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).comp Q =
      ContinuousLinearMap.id ℝ _) :
    ∃ ζ : W1p V q,
      ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w ζ = 0 ∧
        ⇑(continuousValue q ζ) = fun z ↦ fderiv ℝ w z (1, 0) := by
  have : Nontrivial (Lp V q stripMeasure) := nontrivial_Lp_stripMeasure hqt
  obtain ⟨ζ, hζ, hζj⟩ := ω.exists_mem_ker_floerSobolevOperator_coe_eq_toLp_jet hqt hH hJ hw hper hF
    (ω.memLp_floerJetCoeff_of_comp_eq_id hQ) hj
  refine ⟨ζ, hζ, coe_continuousValue_eq_of_ae_eq_jet hq hqt
    ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper s t]) ζ ?_⟩
  rw [hζj]
  exact hj.coeFn_toLp

/-- A two-sided inverse `S` of `(D, ℓ)` restricts to a right inverse `y ↦ S (y, 0)` of `D`, whose
range is the kernel of `ℓ`. -/
private theorem comp_inl_of_inverse_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : E →L[ℝ] F} {ℓ : E →L[ℝ] G} {S : F × G →L[ℝ] E}
    (hS : (D.prod ℓ).comp S = ContinuousLinearMap.id ℝ _)
    (hS' : S.comp (D.prod ℓ) = ContinuousLinearMap.id ℝ _) :
    D.comp (S.comp (ContinuousLinearMap.inl ℝ F G)) = ContinuousLinearMap.id ℝ _ ∧
      ‖S.comp (ContinuousLinearMap.inl ℝ F G)‖ ≤ ‖S‖ ∧
      ∀ e, e ∈ range (S.comp (ContinuousLinearMap.inl ℝ F G)) ↔ ℓ e = 0 := by
  have h (y : F × G) : (D (S y), ℓ (S y)) = y := DFunLike.congr_fun hS y
  refine ⟨ContinuousLinearMap.ext fun y ↦ congrArg Prod.fst (h (y, 0)),
    (S.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ F G)), fun e ↦ ⟨?_, fun he ↦ ⟨D e, ?_⟩⟩⟩
  · rintro ⟨y, rfl⟩
    exact congrArg Prod.snd (h (y, 0))
  · have h' : S (D e, ℓ e) = e := DFunLike.congr_fun hS' e
    rwa [he] at h'

/-- **The glued Floer cylinders form a family parametrized by the neck length.** Let the data `J`,
`H` and the exponent `2 < q < ∞` be as in
`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`. Let `u` and `v` be
`C³` Floer trajectories of period one in `t`, converging to the orbit `x` as there, whose
infinitesimal translations `∂s u` and `∂s v` have jets in `L^q` on the strip, and suppose that `D_u`
and `D_v` have bounded right inverses and index one. Let `zu`, `zv` be points and `lu`, `lv`
functionals with `lu (∂s u zu) ≠ 0` and `lv (∂s v zv) ≠ 0`.

Then there are constants `C'` and `r > 0` and sections `ξ_R ∈ W^{1,q}` such that for every large
gluing parameter `R` the section `ξ_R` satisfies the neck constraints, `‖ξ_R‖ ≤ C' e^{-κ R}` and
`‖ξ_R‖ ≤ r`, and `ξ_R` is the unique `η` satisfying the neck constraints with `‖η‖ ≤ r` for which
`w_R + η` solves the Floer equation almost everywhere on the strip. By
`TauCeti.CylinderSobolev.neckConstraint_eq_zero_iff` the constraints say that `w_R + η` meets the
hyperplanes `lu = lu (u zu)` at `zu - (R, 0)` and `lv = lv (v zv)` at `zv + (R, 0)`. -/
theorem exists_eventually_exists_neckConstraint_eq_zero_ae_floer_preglue_add (ω : SymplecticForm V)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1) (hHp : Periodic H 1) {C₀ : ℝ}
    {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v) {B C κ : ℝ} (hκ : 0 < κ)
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    (huper : ∀ s t, u (s, t + 1) = u (s, t)) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (huF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    (hiu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index = 1)
    (hiv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index = 1)
    {zu zv : ℝ × ℝ} {lu lv : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    (hlv : lv (fderiv ℝ v zv (1, 0)) ≠ 0) :
    ∃ (C' r : ℝ) (ξ : ℝ → W1p V q), 0 < r ∧ ∀ᶠ R in atTop,
      neckConstraint q zu zv lu lv R (ξ R) = 0 ∧ ‖ξ R‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ R‖ ≤ r ∧
        ∀ η : W1p V q, neckConstraint q zu zv lu lv R η = 0 → ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue q η z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q η z)) =
            0) ↔ η = ξ R) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have : Nontrivial V := ⟨_, 0, fun h ↦ hlu ((congrArg lu h).trans (map_zero lu))⟩
  -- The infinitesimal translations lie in the kernels, and cross the levels of `lu` and `lv`.
  obtain ⟨ζu, hζu, hζu0⟩ := exists_ker_continuousValue_eq_fderiv ω hq hqt hH hJ hu huper huF hju hQu
  obtain ⟨ζv, hζv, hζv0⟩ := exists_ker_continuousValue_eq_fderiv ω hq hqt hH hJ hv hvper hvF hjv hQv
  obtain ⟨A, hA⟩ :=
    ω.exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint hq hqt hJ hH
      hJp hHp hx hxp hu1 hv1 hux hdux hvx hdvx hQu hQv hiu hiv hζu hζv
      (by rwa [hζu0] : lu (continuousValue q ζu zu) ≠ 0)
      (by rwa [hζv0] : lv (continuousValue q ζv zv) ≠ 0)
  obtain ⟨C', r, hr, h⟩ := ω.exists_eventually_forall_exists_mem_range_ae_floer_preglue_add hq hqt
    hJ hH hJC hJ'K hJ'L hG'K hG'L hx hxp hu1 hv1 hκ huB hvB hue hdue hve hdve (fun z _ ↦ huF z)
    (fun z _ ↦ hvF z) A.toNNReal
  -- The right inverse `y ↦ S_R (y, 0)` of `D_{w_R}` has the constrained sections as its range.
  obtain ⟨S, hS⟩ := Filter.skolem.1 hA
  have hsol := (h.and hS).mono fun R hR ↦
    have hQ := comp_inl_of_inverse_prod hR.2.1 hR.2.2.1
    hR.1 _ hQ.1 ((hQ.2.1.trans hR.2.2.2).trans (Real.le_coe_toNNReal A))
  obtain ⟨ξ, hξ⟩ := Filter.skolem.1 hsol
  refine ⟨C', r, ξ, hr, ?_⟩
  filter_upwards [hS, hξ] with R hR ⟨hξQ, hξn, hξr, hξη⟩
  have hrange := (comp_inl_of_inverse_prod hR.1 hR.2.1).2.2
  exact ⟨(hrange _).1 hξQ, hξn, hξr, fun η hη ↦ hξη η ((hrange η).2 hη)⟩

end TauCeti.SymplecticForm

namespace TauCeti.Floer

open CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {x : ℝ → V} {u v : ℝ × ℝ → V}
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {ξ : ℝ → W1p V q}

/-- Corrections tending to zero in `W^{1,q}` tend to zero uniformly, along any translations. -/
private theorem tendstoLocallyUniformly_of_eventually_eqOn_add
    (hξ : Tendsto ξ atTop (𝓝 0)) {f : ℝ → ℝ × ℝ → V} {g : ℝ × ℝ → V} {c : ℝ → ℝ × ℝ}
    (hf : ∀ B : ℝ, ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, |z.1| ≤ B → f R z = g z) :
    TendstoLocallyUniformly (fun R z ↦ f R z + continuousValue q (ξ R) (z + c R)) g atTop := by
  have h0 : Tendsto (fun R ↦ ‖continuousValue q (ξ R)‖) atTop (𝓝 0) := by
    simpa using (((continuousValue q).continuous.tendsto 0).comp hξ).norm
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε z₀ ↦
    ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  filter_upwards [hf (|z₀.1| + 1), h0.eventually_lt_const hε] with R hR hRξ z hz
  have hz' : |z.1 - z₀.1| < 1 :=
    (Real.norm_eq_abs _ ▸ norm_fst_le (z - z₀)).trans_lt (mem_ball_iff_norm.1 hz)
  rw [hR z (by linarith [abs_sub_abs_le_abs_sub z.1 z₀.1]), dist_eq_norm, sub_add_cancel_left,
    norm_neg]
  exact ((continuousValue q (ξ R)).norm_coe_le_norm _).trans_lt hRξ

/-- **The glued family breaks at its end, first piece.** Let `ξ_R ∈ W^{1,q}` be corrections
tending to zero as `R → ∞`, such as those of the gluing theorem. Then the translates
`(w_R + ξ_R)(s - R, t)` converge to `u`, locally uniformly. -/
theorem tendstoLocallyUniformly_preglue_add_continuousValue_sub (hξ : Tendsto ξ atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦
      preglue x u v R (z - (R, 0)) + continuousValue q (ξ R) (z - (R, 0))) u atTop := by
  simp only [sub_eq_add_neg _ ((_, 0) : ℝ × ℝ)]
  refine tendstoLocallyUniformly_of_eventually_eqOn_add hξ fun B ↦ ?_
  filter_upwards [eventually_ge_atTop (B + 1)] with R hR z hz
  have := le_abs_self z.1
  rw [preglue_of_le_neg_one (by simp; linarith), neg_add_cancel_right]

/-- **The glued family breaks at its end, second piece.** Let `ξ_R ∈ W^{1,q}` be corrections
tending to zero as `R → ∞`, such as those of the gluing theorem. Then the translates
`(w_R + ξ_R)(s + R, t)` converge to `v`, locally uniformly. -/
theorem tendstoLocallyUniformly_preglue_add_continuousValue_add (hξ : Tendsto ξ atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦
      preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0))) v atTop := by
  refine tendstoLocallyUniformly_of_eventually_eqOn_add hξ fun B ↦ ?_
  filter_upwards [eventually_ge_atTop (B + 1)] with R hR z hz
  have := neg_abs_le z.1
  rw [preglue_of_one_le (by simp; linarith), add_sub_cancel_right]

end TauCeti.Floer
