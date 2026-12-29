/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Translation
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Translate

/-!
# The linearized Floer operator along a long neck, with one condition on each side

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `u` and `v` be Floer
trajectories forming a trajectory broken once at a one-periodic orbit `x`, both regular of index
one. Along the pre-glued map `w_R = TauCeti.Floer.preglue x u v R` the linearized operator
`D_{w_R} : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` is onto with a two-dimensional kernel, for every
large `R`. This file completes it to an isomorphism by two scalar conditions.

For points `zu`, `zv` and functionals `lu`, `lv` on `V`, the **neck constraints** of a section `ξ`
are the two numbers `lu (ξ (zu - (R, 0)))` and `lv (ξ (zv + (R, 0)))`
(`TauCeti.CylinderSobolev.neckConstraint`). They vanish exactly when `w_R + ξ` meets the
hyperplanes `lu = lu (u zu)` and `lv = lv (v zv)` where `w_R` does
(`TauCeti.CylinderSobolev.neckConstraint_eq_zero_iff`). Each of them is the condition
`TauCeti.CylinderSobolev.pointConstraint` at one point of the plane.

* **Approximate kernel.** If `ζ` lies in the kernel of `D_u`, then `D_{w_R}` of its translate
  `ζ(· + R, ·)` tends to zero as `R → ∞`, and likewise for the kernel of `D_v` and the translates by
  `-R` (`TauCeti.SymplecticForm.tendsto_floerSobolevOperator_preglue_translate_left` and
  `TauCeti.SymplecticForm.tendsto_floerSobolevOperator_preglue_translate_right`). No cutoff is
  needed: the translate is small where the operator is not that of its piece. Both hold for
  domain-dependent data that agree on the two halves with the translated data of `u` and `v`
  (`TauCeti.SymplecticForm.tendsto_floerSobolevOperator_preglue_translate_left_of_eventually_eq` and
  `TauCeti.SymplecticForm.tendsto_floerSobolevOperator_preglue_translate_right_of_eventually_eq`).
* **The constraints separate the two translates.** On `ζ_u(· + R, ·)` they tend to
  `(lu (ζ_u zu), 0)`, and on `ζ_v(· - R, ·)` to `(0, lv (ζ_v zv))`, since a section in `W^{1,q}`
  decays along the ends.
* **Uniform invertibility.** So if `lu (ζ_u zu) ≠ 0` and `lv (ζ_v zv) ≠ 0`, the operator
  `(D_{w_R}, neck constraints)` onto `L^q × ℝ²` has an inverse bounded independently of `R`
  (`exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint`, in the
  namespace `TauCeti.SymplecticForm`). In particular this holds when `lu (∂s u zu) ≠ 0` and
  `lv (∂s v zv) ≠ 0`, for the kernel elements `∂s u` and `∂s v`
  (`exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint_of_fderiv`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing index-one trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on uniform right inverses along long necks.
-/

public section

open Filter Set Function MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

namespace CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The neck constraints.** For points `zu`, `zv` of the plane, functionals `lu`, `lv` on `V` and
a gluing parameter `R`, the pair of linear conditions
`ξ ↦ (lu (ξ (zu - (R, 0))), lv (ξ (zv + (R, 0))))` on `W^{1,q}(ℝ × S¹, V)`, read through the
continuous representative: one at the place where a pre-glued map runs through `u zu`, one where
it runs through `v zv`. -/
noncomputable def neckConstraint (q : ℝ≥0∞) [Fact (1 ≤ q)] (zu zv : ℝ × ℝ)
    (lu lv : V →L[ℝ] ℝ) (R : ℝ) : W1p V q →L[ℝ] ℝ × ℝ :=
  (pointConstraint q (zu - (R, 0)) lu).prod (pointConstraint q (zv + (R, 0)) lv)

/-- The neck constraints read the continuous representative at `zu - (R, 0)` and `zv + (R, 0)`. -/
@[simp]
theorem neckConstraint_apply (zu zv : ℝ × ℝ) (lu lv : V →L[ℝ] ℝ) (R : ℝ) (ξ : W1p V q) :
    neckConstraint q zu zv lu lv R ξ =
      (lu (continuousValue q ξ (zu - (R, 0))), lv (continuousValue q ξ (zv + (R, 0)))) := by
  simp [neckConstraint]

/-- **The geometric meaning of the neck constraints.** Along the pre-glued map
`w_R = TauCeti.Floer.preglue x u v R`, with `R` so large that `zu - (R, 0)` and `zv + (R, 0)` lie on
the two sides of its interpolation region, the section `ξ` satisfies the neck constraints exactly
when `w_R + ξ` passes through the hyperplane `lu = lu (u zu)` at `zu - (R, 0)` and through the
hyperplane `lv = lv (v zv)` at `zv + (R, 0)`, as the pre-glued map itself does. -/
theorem neckConstraint_eq_zero_iff {x : ℝ → V} {u v : ℝ × ℝ → V} {zu zv : ℝ × ℝ}
    {lu lv : V →L[ℝ] ℝ} {R : ℝ} (hzu : zu.1 - R ≤ -1) (hzv : 1 ≤ zv.1 + R) (ξ : W1p V q) :
    neckConstraint q zu zv lu lv R ξ = 0 ↔
      lu (Floer.preglue x u v R (zu - (R, 0)) + continuousValue q ξ (zu - (R, 0))) = lu (u zu) ∧
        lv (Floer.preglue x u v R (zv + (R, 0)) + continuousValue q ξ (zv + (R, 0))) =
          lv (v zv) := by
  rw [Floer.preglue_of_le_neg_one (by simpa using hzu),
    Floer.preglue_of_one_le (by simpa using hzv)]
  simp [Prod.mk_eq_zero]

/-- The neck constraints are bounded independently of the gluing parameter. -/
theorem norm_neckConstraint_le (zu zv : ℝ × ℝ) (lu lv : V →L[ℝ] ℝ) (R : ℝ) :
    ‖neckConstraint q zu zv lu lv R‖ ≤ max ‖lu‖ ‖lv‖ * ‖continuousValue (V := V) q‖ := by
  rw [neckConstraint, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine max_le ((norm_pointConstraint_le _ lu).trans ?_) ((norm_pointConstraint_le _ lv).trans ?_)
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-- For `2 < q < ∞`, as the neck grows, the neck constraints of the translate `ζ(· + R, ·)` tend
to `(lu (ζ zu), 0)`. -/
theorem tendsto_neckConstraint_translate_left (hq : 2 < q) (hqt : q ≠ ∞) (zu zv : ℝ × ℝ)
    (lu lv : V →L[ℝ] ℝ) (ζ : W1p V q) :
    Tendsto (fun R ↦ neckConstraint q zu zv lu lv R
      (StripSobolev.translate q (testSection V) R ζ)) atTop
        (𝓝 (lu (continuousValue q ζ zu), 0)) := by
  have h : Tendsto (fun R : ℝ ↦ zv + (R, 0) + (R, 0)) atTop (comap Prod.fst (cocompact ℝ)) := by
    refine tendsto_comap_iff.2 (Tendsto.mono_right ?_ atTop_le_cocompact)
    simp only [comp_def, Prod.fst_add]
    exact (tendsto_atTop_add_const_left _ _ tendsto_id).atTop_add_atTop tendsto_id
  have h' := (lv.continuous.tendsto 0).comp
    ((tendsto_continuousValue_comap_fst_cocompact hq hqt ζ).comp h)
  rw [map_zero] at h'
  simp only [neckConstraint_apply, continuousValue_translate hq hqt, sub_add_cancel]
  exact tendsto_const_nhds.prodMk_nhds h'

/-- For `2 < q < ∞`, as the neck grows, the neck constraints of the translate `ζ(· - R, ·)` tend
to `(0, lv (ζ zv))`. -/
theorem tendsto_neckConstraint_translate_right (hq : 2 < q) (hqt : q ≠ ∞) (zu zv : ℝ × ℝ)
    (lu lv : V →L[ℝ] ℝ) (ζ : W1p V q) :
    Tendsto (fun R ↦ neckConstraint q zu zv lu lv R
      (StripSobolev.translate q (testSection V) (-R) ζ)) atTop
        (𝓝 (0, lv (continuousValue q ζ zv))) := by
  have h : Tendsto (fun R : ℝ ↦ zu - (R, 0) + (-R, 0)) atTop (comap Prod.fst (cocompact ℝ)) := by
    refine tendsto_comap_iff.2 (Tendsto.mono_right ?_ atBot_le_cocompact)
    simp only [comp_def, Prod.fst_add, sub_eq_add_neg]
    exact (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot).atBot_add_atBot
      tendsto_neg_atTop_atBot
  have h' := (lu.continuous.tendsto 0).comp
    ((tendsto_continuousValue_comap_fst_cocompact hq hqt ζ).comp h)
  rw [map_zero] at h'
  have e (R : ℝ) : zv + (R, 0) + (-R, 0) = zv := by ext <;> simp
  simp only [neckConstraint_apply, continuousValue_translate hq hqt, e]
  exact h'.prodMk_nhds tendsto_const_nhds

end CylinderSobolev

namespace SymplecticForm

open Floer CylinderSobolev
open StripSobolev (jet stripMeasure nontrivial_Lp_stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V} {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ}

/-- As the neck grows, the linearized operator along the pre-glued map, for data
`(J_R, K_s^R, K_t^R)` that agree on the two halves with the translated data of `u` and of `v`,
approaches the operator of the glued coefficient field in operator norm. -/
private theorem tendsto_norm_floerSobolevOperator_preglue_sub_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure) :
    Tendsto (fun R ↦ ‖ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R) -
      (jetOperator q stripMeasure (uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
        (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R))).comp (W1p V q).subtypeL‖) atTop (𝓝 0) :=
  NormedAddGroup.tendsto_nhds_zero.2 fun _ hε ↦
    (ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (q := q) hJ hH hJp hHp
      hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv (half_pos hε)).mono fun _ hR ↦
        (Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)).trans_lt
          (hR.trans_lt (half_lt_self hε))

/-- **Translates of the kernel of one piece are nearly in the kernel along the pre-glued map, for
domain-dependent data.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq`, for
a finite exponent `q`, let `ζ` lie in the kernel of the linearized operator `D_u` of the data
`(J_u, K_s^u, K_t^u)`. Then the linearized operators along `w_R` of the data `(J_R, K_s^R, K_t^R)`
send the translates `ζ(· + R, ·)` to sections that tend to zero in `L^q` as the neck grows. -/
theorem tendsto_floerSobolevOperator_preglue_translate_left_of_eventually_eq
    (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {ζ : W1p V q} (hζ : ω.floerSobolevOperator q Ju Ksu Ktu u ζ = 0) :
    Tendsto (fun R ↦ ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)
      (StripSobolev.translate q (testSection V) R ζ)) atTop (𝓝 0) := by
  have ha (R : ℝ) : ‖StripSobolev.translate q (testSection V) R ζ‖ ≤ ‖ζ‖ :=
    (LinearIsometryEquiv.norm_map _ ζ).le
  refine ContinuousLinearMap.tendsto_apply_of_tendsto_norm_sub
    (ω.tendsto_norm_floerSobolevOperator_preglue_sub_of_eventually_eq (q := q) hJ hH hJp hHp hx hxp
      hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv) (.of_forall ha) ?_
  have h := StripSobolev.tendsto_jetOperator_gluedCoeff_translateLp_sub_left hq hMu hMv
    (ζ : Lp (V × V × V) q stripMeasure)
  rw [floerSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hζ
  simpa [hζ] using h

/-- **Translates of the kernel of one piece are nearly in the kernel along the pre-glued map.**
Under the hypotheses of
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le`, for a finite exponent
`q`, let `ζ` lie in the kernel of `D_u`. Then `D_{w_R} (ζ(· + R, ·))` tends to zero in `L^q` as
the neck grows. -/
theorem tendsto_floerSobolevOperator_preglue_translate_left (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {ζ : W1p V q}
    (hζ : ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u ζ = 0) :
    Tendsto (fun R ↦ ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      (preglue x u v R) (StripSobolev.translate q (testSection V) R ζ)) atTop (𝓝 0) :=
  ω.tendsto_floerSobolevOperator_preglue_translate_left_of_eventually_eq (Jg := fun _ p ↦ J p.2)
    (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2) hq hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv hζ

/-- **Translates of the kernel of the second piece are nearly in the kernel along the pre-glued map,
for domain-dependent data.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq`, for
a finite exponent `q`, let `ζ` lie in the kernel of the linearized operator `D_v` of the data
`(J_v, K_s^v, K_t^v)`. Then the linearized operators along `w_R` of the data `(J_R, K_s^R, K_t^R)`
send the translates `ζ(· - R, ·)` to sections that tend to zero in `L^q` as the neck grows. -/
theorem tendsto_floerSobolevOperator_preglue_translate_right_of_eventually_eq
    (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {ζ : W1p V q} (hζ : ω.floerSobolevOperator q Jv Ksv Ktv v ζ = 0) :
    Tendsto (fun R ↦ ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)
      (StripSobolev.translate q (testSection V) (-R) ζ)) atTop (𝓝 0) := by
  have ha (R : ℝ) : ‖StripSobolev.translate q (testSection V) (-R) ζ‖ ≤ ‖ζ‖ :=
    (LinearIsometryEquiv.norm_map _ ζ).le
  refine ContinuousLinearMap.tendsto_apply_of_tendsto_norm_sub
    (ω.tendsto_norm_floerSobolevOperator_preglue_sub_of_eventually_eq (q := q) hJ hH hJp hHp hx hxp
      hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv) (.of_forall ha) ?_
  have h := StripSobolev.tendsto_jetOperator_gluedCoeff_translateLp_sub_right hq hMu hMv
    (ζ : Lp (V × V × V) q stripMeasure)
  rw [floerSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hζ
  simpa [hζ] using h

/-- **Translates of the kernel of the second piece are nearly in the kernel along the pre-glued
map.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le`, for a finite exponent
`q`, let `ζ` lie in the kernel of `D_v`. Then `D_{w_R} (ζ(· - R, ·))` tends to zero in `L^q` as
the neck grows. -/
theorem tendsto_floerSobolevOperator_preglue_translate_right (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {ζ : W1p V q}
    (hζ : ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ = 0) :
    Tendsto (fun R ↦ ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      (preglue x u v R) (StripSobolev.translate q (testSection V) (-R) ζ)) atTop (𝓝 0) :=
  ω.tendsto_floerSobolevOperator_preglue_translate_right_of_eventually_eq (Jg := fun _ p ↦ J p.2)
    (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2) hq hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv hζ

/-- **The linearized operator with the neck constraints is uniformly invertible.** Let
`2 < q < ∞`, let `u` and `v` converge to the one-periodic orbit `x` in `C¹`, uniformly in `t`, as
`s → +∞` and `s → -∞`, and suppose that `D_u` and `D_v` are onto, with bounded right inverses, and
of index one. Let `ζ_u` and `ζ_v` be elements of their kernels with `lu (ζ_u zu) ≠ 0` and
`lv (ζ_v zv) ≠ 0`. Then for every large gluing parameter `R` the operator
`(D_{w_R}, ℓ_R) : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V) × ℝ²`, where `ℓ_R` are the neck constraints
`TauCeti.CylinderSobolev.neckConstraint`, is invertible, with an inverse of norm at most a constant
independent of `R`. -/
theorem exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint
    (ω : SymplecticForm V) (hq : 2 < q) (hqt : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    (hiu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index = 1)
    (hiv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index = 1)
    {zu zv : ℝ × ℝ} {lu lv : V →L[ℝ] ℝ} {ζu ζv : W1p V q}
    (hζu : ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u ζu = 0)
    (hζv : ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζv = 0)
    (hlu : lu (continuousValue q ζu zu) ≠ 0) (hlv : lv (continuousValue q ζv zv) ≠ 0) :
    ∃ C : ℝ, ∀ᶠ R in atTop, ∃ S : Lp V q stripMeasure × (ℝ × ℝ) →L[ℝ] W1p V q,
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).prod (neckConstraint q zu zv lu lv R)).comp S =
            ContinuousLinearMap.id ℝ _ ∧
        S.comp ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).prod (neckConstraint q zu zv lu lv R)) =
            ContinuousLinearMap.id ℝ _ ∧
        ‖S‖ ≤ C := by
  -- The coefficients along `u` and `v` are essentially bounded, since `D_u` and `D_v` are onto.
  have : Nontrivial V := ⟨_, 0, fun h ↦ hlu ((congrArg lu h).trans (map_zero lu))⟩
  have : Nontrivial (Lp V q stripMeasure) := nontrivial_Lp_stripMeasure hqt
  have hMu := ω.memLp_floerJetCoeff_of_comp_eq_id hQu
  have hMv := ω.memLp_floerJetCoeff_of_comp_eq_id hQv
  -- Normalize the kernel elements: their translates are the two families along the neck.
  set ζu' := (lu (continuousValue q ζu zu))⁻¹ • ζu with hζu'
  set ζv' := (lv (continuousValue q ζv zv))⁻¹ • ζv with hζv'
  have hu1 : lu (continuousValue q ζu' zu) = 1 := by simp [hζu', hlu]
  have hv1 : lv (continuousValue q ζv' zv) = 1 := by simp [hζv', hlv]
  -- Let `P_R` have the two translates as columns: it nearly inverts the constraints in the kernel.
  set a := fun R ↦ StripSobolev.translate q (testSection V) R ζu'
  set b := fun R ↦ StripSobolev.translate q (testSection V) (-R) ζv'
  have hDa := ω.tendsto_floerSobolevOperator_preglue_translate_left hqt hJ hH hJp hHp hx hxp hu hv
    hux hdux hvx hdvx hMu hMv (ζ := ζu') (by rw [hζu', map_smul, hζu, smul_zero])
  have hDb := ω.tendsto_floerSobolevOperator_preglue_translate_right hqt hJ hH hJp hHp hx hxp hu hv
    hux hdux hvx hdvx hMu hMv (ζ := ζv') (by rw [hζv', map_smul, hζv, smul_zero])
  have hℓa := (tendsto_neckConstraint_translate_left hq hqt zu zv lu lv ζu').sub_const (1, 0)
  have hℓb := (tendsto_neckConstraint_translate_right hq hqt zu zv lu lv ζv').sub_const (0, 1)
  rw [hu1, sub_self] at hℓa
  rw [hv1, sub_self] at hℓb
  refine ⟨_, ContinuousLinearMap.eventually_exists_inverse_prod_of_tendsto
    (P := fun R ↦ (ContinuousLinearMap.toSpanSingleton ℝ (a R)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (b R))) (m := ‖ζu'‖ + ‖ζv'‖)
    (ω.eventually_exists_rightInverse_floerSobolevOperator_preglue hJ hH hJp hHp hx hxp hu hv hux
      hdux hvx hdvx hQu hQv)
    ((ω.eventually_finrank_ker_floerSobolevOperator_preglue_eq_two hqt hJ hH hJp hHp hx hxp hu hv
      hux hdux hvx hdvx hMu hMv hQu hQv hiu hiv).mono fun R hR ↦
        ⟨.of_finrank_eq_succ hR, hR.trans (by simp)⟩)
    (.of_forall (norm_neckConstraint_le zu zv lu lv)) (.of_forall fun R ↦ ?_)
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦
      ContinuousLinearMap.opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one _)
        (by simpa using hDa.norm.add hDb.norm))
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦
      ContinuousLinearMap.opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one _)
        (by simpa using hℓa.norm.add hℓb.norm))⟩
  refine (ContinuousLinearMap.opNorm_coprod_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_toSpanSingleton]
  exact (congrArg₂ _ (LinearIsometryEquiv.norm_map _ ζu') (LinearIsometryEquiv.norm_map _ ζv')).le

/-- **Uniform invertibility along a broken trajectory.** The case of
`exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint` in which the
kernel elements are the infinitesimal translations `∂s u` and `∂s v`. Let the data, `u`, `v` and `x`
be as there, and let `u` and `v` be `C³` Floer trajectories of period one in `t` whose infinitesimal
translations have jets in `L^q` on the strip, with `lu (∂s u zu) ≠ 0` and
`lv (∂s v zv) ≠ 0`. Then for every large gluing parameter `R` the operator `D_{w_R}` with the neck
constraints is invertible, with an inverse of norm at most a constant independent of `R`. -/
theorem exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint_of_fderiv
    (ω : SymplecticForm V) (hq : 2 < q) (hqt : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    (hiu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index = 1)
    (hiv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index = 1)
    (huper : ∀ s t, u (s, t + 1) = u (s, t)) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (huF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure)
    {zu zv : ℝ × ℝ} {lu lv : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    (hlv : lv (fderiv ℝ v zv (1, 0)) ≠ 0) :
    ∃ C : ℝ, ∀ᶠ R in atTop, ∃ S : Lp V q stripMeasure × (ℝ × ℝ) →L[ℝ] W1p V q,
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).prod (neckConstraint q zu zv lu lv R)).comp S =
            ContinuousLinearMap.id ℝ _ ∧
        S.comp ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).prod (neckConstraint q zu zv lu lv R)) =
            ContinuousLinearMap.id ℝ _ ∧
        ‖S‖ ≤ C := by
  have : Nontrivial V := ⟨_, 0, fun h ↦ hlu ((congrArg lu h).trans (map_zero lu))⟩
  have : Nontrivial (Lp V q stripMeasure) := nontrivial_Lp_stripMeasure hqt
  -- The infinitesimal translations lie in the kernels, and cross the levels of `lu` and `lv`.
  obtain ⟨ζu, hζu, hζu0⟩ := ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hq hqt
    hH hJ hu huper huF (ω.memLp_floerJetCoeff_of_comp_eq_id hQu) hju
  obtain ⟨ζv, hζv, hζv0⟩ := ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hq hqt
    hH hJ hv hvper hvF (ω.memLp_floerJetCoeff_of_comp_eq_id hQv) hjv
  exact ω.exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint hq hqt
    hJ hH hJp hHp hx hxp (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) hux hdux hvx hdvx hQu hQv
    hiu hiv (LinearMap.mem_ker.1 hζu) (LinearMap.mem_ker.1 hζv) (by rwa [hζu0]) (by rwa [hζv0])

end SymplecticForm

end TauCeti
