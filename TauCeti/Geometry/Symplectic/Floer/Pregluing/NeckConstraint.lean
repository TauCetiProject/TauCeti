/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Translation
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Normed.Operator.Bordered
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Translate
import TauCeti.LinearAlgebra.Prod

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
(`TauCeti.CylinderSobolev.neckConstraint_eq_zero_iff`).

* **Approximate kernel.** If `ζ` lies in the kernel of `D_u`, then `D_{w_R}` of its translate
  `ζ(· + R, ·)` tends to zero as `R → ∞`, and likewise for the kernel of `D_v` and the translates by
  `-R` (`TauCeti.SymplecticForm.tendsto_floerSobolevOperator_preglue_translate_left` and
  `TauCeti.SymplecticForm.tendsto_floerSobolevOperator_preglue_translate_right`). No cutoff is
  needed: the translate is small where the operator is not that of its piece.
* **The constraints separate the two translates.** On `ζ_u(· + R, ·)` they tend to
  `(lu (ζ_u zu), 0)`, and on `ζ_v(· - R, ·)` to `(0, lv (ζ_v zv))`, since a section in `W^{1,q}`
  decays along the ends.
* **Uniform invertibility.** So if `lu (ζ_u zu) ≠ 0` and `lv (ζ_v zv) ≠ 0`, the operator
  `(D_{w_R}, neck constraints)` onto `L^q × ℝ²` has an inverse bounded independently of `R`
  (`exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint`, in the
  namespace `TauCeti.SymplecticForm`).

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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The neck constraints.** For points `zu`, `zv` of the plane, functionals `lu`, `lv` on `V` and
a gluing parameter `R`, the pair of linear conditions
`ξ ↦ (lu (ξ (zu - (R, 0))), lv (ξ (zv + (R, 0))))` on `W^{1,q}(ℝ × S¹, V)`, read through the
continuous representative: one at the place where a pre-glued map runs through `u zu`, one where
it runs through `v zv`. -/
noncomputable def neckConstraint (q : ℝ≥0∞) [Fact (1 ≤ q)] (zu zv : ℝ × ℝ)
    (lu lv : V →L[ℝ] ℝ) (R : ℝ) : W1p V q →L[ℝ] ℝ × ℝ :=
  ((lu.comp (BoundedContinuousFunction.evalCLM ℝ (zu - (R, 0)))).prod
    (lv.comp (BoundedContinuousFunction.evalCLM ℝ (zv + (R, 0))))).comp (continuousValue q)

/-- The neck constraints read the continuous representative at `zu - (R, 0)` and `zv + (R, 0)`. -/
@[simp]
theorem neckConstraint_apply (zu zv : ℝ × ℝ) (lu lv : V →L[ℝ] ℝ) (R : ℝ) (ξ : W1p V q) :
    neckConstraint q zu zv lu lv R ξ =
      (lu (continuousValue q ξ (zu - (R, 0))), lv (continuousValue q ξ (zv + (R, 0)))) :=
  (rfl)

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
    Floer.preglue_of_one_le (by simpa using hzv), sub_add_cancel, add_sub_cancel_right,
    neckConstraint_apply, Prod.mk_eq_zero, map_add lu, map_add lv, add_eq_left, add_eq_left]

/-- The neck constraints are bounded independently of the gluing parameter. -/
theorem norm_neckConstraint_le (zu zv : ℝ × ℝ) (lu lv : V →L[ℝ] ℝ) (R : ℝ) :
    ‖neckConstraint q zu zv lu lv R‖ ≤ max ‖lu‖ ‖lv‖ * ‖continuousValue (V := V) q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  have h (l : V →L[ℝ] ℝ) (z : ℝ × ℝ) :
      ‖l (continuousValue q ξ z)‖ ≤ ‖l‖ * ‖continuousValue (V := V) q‖ * ‖ξ‖ := by
    rw [mul_assoc]
    exact l.le_opNorm_of_le (((continuousValue q ξ).norm_coe_le_norm z).trans
      ((continuousValue q).le_opNorm ξ))
  rw [neckConstraint_apply, Prod.norm_def]
  refine max_le ((h lu _).trans ?_) ((h lv _).trans ?_)
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-- As the neck grows, the neck constraints of the translate `ζ(· + R, ·)` tend to
`(lu (ζ zu), 0)`. -/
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

/-- As the neck grows, the neck constraints of the translate `ζ(· - R, ·)` tend to
`(0, lv (ζ zv))`. -/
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
open StripSobolev (stripMeasure nontrivial_Lp_stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The norm of `T ∘ P - P₀` on the plane, for `P` with columns `a`, `b`, is at most the sum of
those of its columns. -/
private theorem norm_comp_coprod_toSpanSingleton_sub_le {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] G)
    (P₀ : ℝ × ℝ →L[ℝ] G) (a b : E) :
    ‖T.comp ((ContinuousLinearMap.toSpanSingleton ℝ a).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ b)) - P₀‖ ≤
      ‖T a - P₀ (1, 0)‖ + ‖T b - P₀ (0, 1)‖ := by
  have h : T.comp ((ContinuousLinearMap.toSpanSingleton ℝ a).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ b)) - P₀ =
        (ContinuousLinearMap.toSpanSingleton ℝ (T a - P₀ (1, 0))).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (T b - P₀ (0, 1))) := by
    ext <;> simp
  rw [h]
  refine (ContinuousLinearMap.opNorm_coprod_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_toSpanSingleton]

/-- If operators `D_R` are eventually within any `ε > 0` of `G_R`, and `G_R` tends to zero along a
bounded family `a_R`, then so does `D_R`. -/
private theorem tendsto_apply_of_tendsto_sub {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {D T : ℝ → E →L[ℝ] G}
    (hDT : ∀ ε > 0, ∀ᶠ R in atTop, ‖D R - T R‖ ≤ ε) {a : ℝ → E} {m : ℝ} (ha : ∀ R, ‖a R‖ ≤ m)
    (hT : Tendsto (fun R ↦ T R (a R)) atTop (𝓝 0)) :
    Tendsto (fun R ↦ D R (a R)) atTop (𝓝 0) := by
  have h : Tendsto (fun R ↦ ‖D R - T R‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 <| Metric.tendsto_nhds.2 fun ε hε ↦ by
      filter_upwards [hDT (ε / 2) (half_pos hε)] with R hR
      rw [dist_zero_right]
      exact hR.trans_lt (half_lt_self hε)
  have h' : Tendsto (fun R ↦ (D R - T R) (a R)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun R ↦ (D R - T R).le_opNorm_of_le (ha R)) (by simpa using h.mul_const m)
  simpa using h'.add hT

/-- A right inverse of an operator `D`, with a two-dimensional kernel, completed by two conditions
is a two-sided inverse. -/
private theorem comp_eq_id_of_finrank_ker_eq_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : E →L[ℝ] F}
    {ℓ : E →L[ℝ] ℝ × ℝ} (hD : Module.finrank ℝ D.ker = 2) {S : F × (ℝ × ℝ) →L[ℝ] E}
    (hS : (D.prod ℓ).comp S = ContinuousLinearMap.id ℝ _) :
    S.comp (D.prod ℓ) = ContinuousLinearMap.id ℝ _ := by
  have hr : Function.RightInverse S (D.prod ℓ) := fun y ↦ DFunLike.congr_fun hS y
  have : FiniteDimensional ℝ D.ker := .of_finrank_eq_succ hD
  have hs : Surjective ((D : E →ₗ[ℝ] F).prod (ℓ : E →ₗ[ℝ] ℝ × ℝ)) := hr.surjective
  have hb := LinearMap.surjective_prod_iff.1 hs
  have hi : Injective ((D : E →ₗ[ℝ] F).prod (ℓ : E →ₗ[ℝ] ℝ × ℝ)) :=
    (LinearMap.bijective_prod_iff.2 ⟨hb.1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [show Module.finrank ℝ (LinearMap.ker (D : E →ₗ[ℝ] F)) = 2 from hD]; simp)).2 hb.2,
        hb.2⟩).1
  exact ContinuousLinearMap.ext fun e ↦ hi (hr (D.prod ℓ e))

/-- Operators `D_R` with uniformly bounded right inverses and two-dimensional kernels, completed by
uniformly bounded pairs of conditions `ℓ_R`, are invertible for large `R` with uniformly bounded
inverses, as soon as `D_R` tends to zero along two bounded families `a_R` and `b_R` on which `ℓ_R`
tends to `(1, 0)` and `(0, 1)`. -/
private theorem eventually_exists_inverse_prod_of_tendsto {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {D : ℝ → E →L[ℝ] F} {ℓ : ℝ → E →L[ℝ] ℝ × ℝ} {a b : ℝ → E} {C L m m' : ℝ}
    (hC : 0 ≤ C) (hD : ∀ᶠ R in atTop, ∃ Q : F →L[ℝ] E,
      (D R).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C)
    (hker : ∀ᶠ R in atTop, Module.finrank ℝ (D R).ker = 2) (hℓ : ∀ R, ‖ℓ R‖ ≤ L)
    (ha : ∀ R, ‖a R‖ ≤ m) (hb : ∀ R, ‖b R‖ ≤ m')
    (hDa : Tendsto (fun R ↦ D R (a R)) atTop (𝓝 0))
    (hDb : Tendsto (fun R ↦ D R (b R)) atTop (𝓝 0))
    (hℓa : Tendsto (fun R ↦ ℓ R (a R)) atTop (𝓝 (1, 0)))
    (hℓb : Tendsto (fun R ↦ ℓ R (b R)) atTop (𝓝 (0, 1))) :
    ∀ᶠ R in atTop, ∃ S : F × (ℝ × ℝ) →L[ℝ] E,
      ((D R).prod (ℓ R)).comp S = ContinuousLinearMap.id ℝ _ ∧
        S.comp ((D R).prod (ℓ R)) = ContinuousLinearMap.id ℝ _ ∧
        ‖S‖ ≤ 2 * (C + (m + m') * (1 + L * C)) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hℓ 0)
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, δ * (1 + L * C) ≤ 1 / 2 :=
    ⟨1 / 2 / (1 + L * C), by positivity, (div_mul_cancel₀ _ (by positivity)).le⟩
  have hA : ∀ᶠ R in atTop, ‖D R (a R)‖ + ‖D R (b R)‖ ≤ δ :=
    (hDa.norm.add hDb.norm).eventually (ge_mem_nhds (by simpa using hδ0))
  have hB : ∀ᶠ R in atTop, ‖ℓ R (a R) - (1, 0)‖ + ‖ℓ R (b R) - (0, 1)‖ ≤ δ :=
    ((hℓa.sub_const (1, 0)).norm.add (hℓb.sub_const (0, 1)).norm).eventually
      (ge_mem_nhds (by simpa using hδ0))
  filter_upwards [hA, hB, hD, hker] with R hRA hRB ⟨Q, hQ, hQn⟩ hk
  -- Let `P` have the columns `a_R` and `b_R`: it nearly inverts `ℓ_R` in the kernel of `D_R`.
  set P := (ContinuousLinearMap.toSpanSingleton ℝ (a R)).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ (b R))
  have hP : ‖P‖ ≤ m + m' := by
    refine (ContinuousLinearMap.opNorm_coprod_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_toSpanSingleton]
    exact add_le_add (ha R) (hb R)
  have hDP : ‖(D R).comp P‖ ≤ δ := by
    have h := norm_comp_coprod_toSpanSingleton_sub_le (D R) 0 (a R) (b R)
    simp only [_root_.zero_apply, sub_zero] at h
    exact h.trans hRA
  obtain ⟨S, hS, hSn⟩ := ContinuousLinearMap.exists_rightInverse_prod_of_norm_comp_le hQ hQn (hℓ R)
    hP hDP ((norm_comp_coprod_toSpanSingleton_sub_le _ _ (a R) (b R)).trans hRB) hδ
  exact ⟨S, hS, comp_eq_id_of_finrank_ker_eq_two hk hS, hSn⟩

/-- **Translates of the kernel of one piece are nearly in the kernel along the pre-glued map.**
Under the hypotheses of
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le`, let `ζ` lie in the
kernel of `D_u`. Then `D_{w_R} (ζ(· + R, ·))` tends to zero in `L^q` as the neck grows. -/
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
      (preglue x u v R) (StripSobolev.translate q (testSection V) R ζ)) atTop (𝓝 0) := by
  have hd (ε : ℝ) (hε : 0 < ε) :=
    ω.eventually_norm_floerSobolevOperator_preglue_sub_le (q := q) hJ hH hJp hHp hx hxp hu hv hux
      hdux hvx hdvx hMu hMv hε
  have ha (R : ℝ) : ‖StripSobolev.translate q (testSection V) R ζ‖ ≤ ‖ζ‖ :=
    (LinearIsometryEquiv.norm_map _ ζ).le
  refine tendsto_apply_of_tendsto_sub hd ha ?_
  have h := StripSobolev.tendsto_jetOperator_gluedCoeff_translateLp_sub_left hq hMu hMv
    (ζ : Lp (V × V × V) q stripMeasure)
  rw [floerSobolevOperator_def] at hζ
  simpa [show jetOperator q stripMeasure _ (ζ : Lp (V × V × V) q stripMeasure) = 0 from hζ] using h

/-- **Translates of the kernel of the second piece are nearly in the kernel along the pre-glued
map.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le`, let `ζ` lie in the
kernel of `D_v`. Then `D_{w_R} (ζ(· - R, ·))` tends to zero in `L^q` as the neck grows. -/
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
      (preglue x u v R) (StripSobolev.translate q (testSection V) (-R) ζ)) atTop (𝓝 0) := by
  have hd (ε : ℝ) (hε : 0 < ε) :=
    ω.eventually_norm_floerSobolevOperator_preglue_sub_le (q := q) hJ hH hJp hHp hx hxp hu hv hux
      hdux hvx hdvx hMu hMv hε
  have ha (R : ℝ) : ‖StripSobolev.translate q (testSection V) (-R) ζ‖ ≤ ‖ζ‖ :=
    (LinearIsometryEquiv.norm_map _ ζ).le
  refine tendsto_apply_of_tendsto_sub hd ha ?_
  have h := StripSobolev.tendsto_jetOperator_gluedCoeff_translateLp_sub_right hq hMu hMv
    (ζ : Lp (V × V × V) q stripMeasure)
  rw [floerSobolevOperator_def] at hζ
  simpa [show jetOperator q stripMeasure _ (ζ : Lp (V × V × V) q stripMeasure) = 0 from hζ] using h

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
  exact ⟨_, eventually_exists_inverse_prod_of_tendsto (by positivity)
    (ω.eventually_exists_rightInverse_floerSobolevOperator_preglue hJ hH hJp hHp hx hxp hu hv hux
      hdux hvx hdvx hQu hQv)
    (ω.eventually_finrank_ker_floerSobolevOperator_preglue_eq_two hqt hJ hH hJp hHp hx hxp hu hv
      hux hdux hvx hdvx hMu hMv hQu hQv hiu hiv)
    (norm_neckConstraint_le zu zv lu lv)
    (fun R ↦ (LinearIsometryEquiv.norm_map (StripSobolev.translate q (testSection V) R) ζu').le)
    (fun R ↦ (LinearIsometryEquiv.norm_map (StripSobolev.translate q (testSection V) (-R)) ζv').le)
    (ω.tendsto_floerSobolevOperator_preglue_translate_left hqt hJ hH hJp hHp hx hxp hu hv
      hux hdux hvx hdvx hMu hMv (by rw [hζu', map_smul, hζu, smul_zero]))
    (ω.tendsto_floerSobolevOperator_preglue_translate_right hqt hJ hH hJp hHp hx hxp hu hv
      hux hdux hvx hdvx hMu hMv (by rw [hζv', map_smul, hζv, smul_zero]))
    (hu1 ▸ tendsto_neckConstraint_translate_left hq hqt zu zv lu lv ζu')
    (hv1 ▸ tendsto_neckConstraint_translate_right hq hqt zu zv lu lv ζv')⟩

end SymplecticForm

end TauCeti
