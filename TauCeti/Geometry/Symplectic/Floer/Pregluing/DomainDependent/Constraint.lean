/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.NeckConstraint
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Gluing a trajectory to a rigid cylinder of domain-dependent data, under a constraint

Let `(V, ω)` be a finite-dimensional symplectic vector space. Let `u` be a Floer cylinder of data
`(J_t, 0, H_t)` that do not depend on `s`, converging to the orbit `x` as `s → ∞`, and let `v` be a
Floer cylinder of data `D = (J_v, K_s, K_t)` on the plane that are equal to `(J_t, 0, H_t)` for
large `-s`, converging to `x` as `s → -∞`. The pre-glued map `w_R = TauCeti.Floer.preglue x u v R`
nearly solves the Floer equation of the translated data `D(s - R, t)`.

Suppose that on `W^{1,q}(ℝ × S¹, V)`, `2 < q < ∞`, the linearized operator `D_u` is onto with
one-dimensional kernel; it is then spanned by `∂_s u`. The cylinder `v` is allowed to be rigid only
as a solution of a family of equations: the equation near `v` has a further term `Φ(ξ, σ)`, for `σ`
in a finite-dimensional space `Λ`, which vanishes at `(0, σ₀)` and has the derivative `(ξ, σ) ↦ ι σ`
there, and `(ξ, σ) ↦ D_v ξ + ι σ` is bijective. For `Λ = Unit` and `Φ = 0` this says that `D_v` is
bijective. In general the datum `D` is the member at `σ₀` of a family of data, and `Φ` is the
difference to the equation at the parameter `σ`.

The data of `u` are invariant under translation in `s` and those of `v` are not, so the solutions
near the maps `w_R` form one family, parametrized by `R`. This file singles out one solution for
each `R` by one real condition, `lu (ξ (zu - (R, 0))) = 0`
(`TauCeti.CylinderSobolev.pointConstraint`), where the functional `lu` does not vanish on
`∂_s u (zu)`. When both cylinders move in families the two conditions
`TauCeti.CylinderSobolev.neckConstraint` play this role.

* `TauCeti.SymplecticForm.`
  `exists_eventually_exists_inverse_coprod_floerSobolevOperator_preglue_comp_sub_prod`: for large
  `R` the linearized operator along `w_R`, stabilized by the translate of `ι`, together with the
  condition is invertible, with an inverse bounded independently of `R`.
* `TauCeti.SymplecticForm.`
  `exists_eventually_exists_pointConstraint_eq_zero_ae_floer_add_parameter_preglue_comp_sub`: for
  large `R` exactly one pair `(ξ_R, σ_R)` in a ball around `(0, σ₀)` that does not depend on `R`
  satisfies the condition and makes `w_R + ξ_R` a solution of the equation at `σ_R`, and the pair
  tends to `(0, σ₀)` exponentially as `R → ∞`.

The translates of `∂_s u` are nearly in the kernel of the linearized operator along `w_R`, and the
condition takes the constant value `lu (∂_s u (zu)) ≠ 0` on them. The index of `D_v` is `-dim Λ`, so
the kernel of the stabilized operator along `w_R` is one-dimensional, and this gives the uniform
inverse. Translation by `R` is an isometry of the Sobolev spaces, so the translate of `Φ` is as
close to its linearization as `Φ` is, uniformly in `R`. The solution comes from the Newton iteration
under the condition,
`TauCeti.SymplecticForm.exists_forall_ae_floer_add_add_iff_eq_of_inverse_prod`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on one-parameter families of Floer data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing trajectories and continuation cylinders.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
-/

public section

open Filter Set Function MeasureTheory Topology
open scoped ENNReal NNReal

namespace TauCeti

namespace SymplecticForm

open Floer CylinderSobolev
open StripSobolev (ae_zero_apply_eq_zero coeFn_translateLp jet measurePreserving_add_strip
  nontrivial_Lp_stripMeasure stripMeasure translateLp)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}
  {Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksv Ktv : ℝ × ℝ → V → ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Translated kernel elements of `D_u` are nearly in the kernel along the pre-glued maps.** Let
`u` and `v` be `C¹` and converge in `C¹` to the orbit `x`, as `s → ∞` and as `s → -∞`, for data as
in the introduction with essentially bounded linearized coefficients. If `D_u ζ = 0`, then the
linearized operators along `w_R` of the data translated by `R` send the translates `ζ(s + R, t)` to
sections that tend to zero in `L^q` as `R → ∞`. -/
theorem tendsto_floerSobolevOperator_preglue_comp_sub_translate (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure) {ζ : W1p V q}
    (hζ : ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u ζ = 0) :
    Tendsto (fun R ↦ ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
      (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)
        (StripSobolev.translate q (testSection V) R ζ)) atTop (𝓝 0) :=
  ω.tendsto_floerSobolevOperator_preglue_translate_left_of_eventually_eq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2) hq hJ hH hJp hHp hx hxp hu hv
    hux hdux hvx hdvx (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv
    (eventually_forall_lt_zero_comp_sub_eq hdv) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hMu hMv hζ

section Stabilized

variable (ω : SymplecticForm V) (hqt : q ≠ ∞)
  (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
  (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
  (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
  (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
  (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
  (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
  (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
  (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
  (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
  {Qu : Lp V q stripMeasure →L[ℝ] W1p V q}
  (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
    ContinuousLinearMap.id ℝ _)
  (hku : Module.finrank ℝ
    (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).ker = 1)
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {ι : Λ →L[ℝ] Lp V q stripMeasure}
  (hbv : Bijective ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι))
include hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdv hMv hQu hbv

/-- For large `R` the operators `(ξ, σ) ↦ D_{w_R} ξ + (ι σ)(s - R, t)` of the data translated by `R`
have right inverses, of norm bounded independently of `R`. -/
private theorem exists_eventually_exists_rightInverse_coprod_preglue_comp_sub
    [Nontrivial (Lp V q stripMeasure)] {T : ℝ}
    (hι : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι σ z = 0) :
    ∃ C : ℝ, ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q × Λ,
      ((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
        (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod
          ((translateLp (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp ι)).comp Q =
            ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  set Dv := ω.floerSobolevOperator q Jv Ksv Ktv v
  have hkv : (Dv.coprod ι).ker = ⊥ := LinearMap.ker_eq_bot.2 hbv.1
  have hfv : FiniteDimensional ℝ (Dv.coprod ι).ker := by rw [hkv]; infer_instance
  obtain ⟨Qv, hQv⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional_ker
    hbv.2
  have hQ₀ := ω.eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2) hJ hH hJp hHp hx hxp hu hv
    hux hdux hvx hdvx (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv
    (eventually_forall_lt_zero_comp_sub_eq hdv) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (ω.memLp_floerJetCoeff_of_comp_eq_id hQu) hMv (ι₁ := (0 : Unit →L[ℝ] _)) (T := T)
    (fun σ ↦ ae_zero_apply_eq_zero σ) hι
    (Q₁ := Qu.prod (0 : Lp V q stripMeasure →L[ℝ] Unit))
    (by rw [ContinuousLinearMap.coprod_zero_comp]; exact hQu) (ContinuousLinearMap.ext hQv)
  -- The zero stabilizer of `D_u` contributes nothing.
  refine ⟨_, hQ₀.mono fun R ⟨Q, hQ, hQn⟩ ↦
    ⟨((ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.snd ℝ Unit Λ)).comp Q, ?_,
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        ?_).trans hQn)⟩⟩
  · rw [← hQ, ← ContinuousLinearMap.comp_assoc]
    congr 1
    ext <;> simp
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]
      exact max_le_max le_rfl (norm_snd_le y.2)

include hqt hku in
/-- For large `R` the kernel of `(ξ, σ) ↦ D_{w_R} ξ + (ι σ)(s - R, t)`, for the data translated by
`R`, is one-dimensional when this operator is onto: its index is that of `D_u`. -/
private theorem eventually_finrank_ker_coprod_preglue_comp_sub
    [Nontrivial (Lp V q stripMeasure)] :
    ∀ᶠ R in atTop, ∀ ι' : Λ →L[ℝ] Lp V q stripMeasure,
      Surjective ((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
        (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod ι') →
      FiniteDimensional ℝ ((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0)))
        (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod ι').ker ∧
      Module.finrank ℝ ((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0)))
        (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod ι').ker =
          1 := by
  set Du := ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u
  set Dv := ω.floerSobolevOperator q Jv Ksv Ktv v
  have : FiniteDimensional ℝ Du.ker := .of_finrank_eq_succ hku
  have hkv : (Dv.coprod ι).ker = ⊥ := LinearMap.ker_eq_bot.2 hbv.1
  have hfv : FiniteDimensional ℝ (Dv.coprod ι).ker := by rw [hkv]; infer_instance
  -- Both operators are Fredholm, and the index of `D_v` is `-dim Λ`.
  have hsu : Surjective Du := fun y ↦ ⟨Qu y, DFunLike.congr_fun hQu y⟩
  have hFu : Du.IsFredholm := .of_surjective hsu
  have hFv : Dv.IsFredholm := .of_surjective_coprod Dv ι hbv.2 hfv
  have := hFv.finite_ker
  have hiv := Dv.index_eq_finrank_ker_coprod_sub_of_surjective ι hbv.2
  rw [hkv, finrank_bot] at hiv
  filter_upwards [ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq
    hqt (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2) hJ hH hJp hHp hx hxp hu
    hv hux hdux hvx hdvx (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv
    (eventually_forall_lt_zero_comp_sub_eq hdv) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (ω.memLp_floerJetCoeff_of_comp_eq_id hQu) hMv hFu hFv] with R ⟨hFR, hiR⟩ ι' hι'
  have := hFR.finite_ker
  have := (hFR.coprod_of_finiteDimensional ι').finite_ker
  have hk := ContinuousLinearMap.finrank_ker_coprod_eq_index_add_of_surjective _ ι' hι'
  rw [hiR, hiv, ContinuousLinearMap.index_of_surjective _ hsu, hku] at hk
  exact ⟨this, by omega⟩

include hqt hku in
/-- **The stabilized linearized operators along the pre-glued maps, with a point condition, are
uniformly invertible.** Let `u` and `v` be `C¹` and converge in `C¹` to the orbit `x`, as `s → ∞`
and as `s → -∞`. Let `D_u` have a bounded right inverse and a kernel of dimension one, and let `ζ`
be in this kernel with `lu (ζ zu) ≠ 0`. Let `ι : Λ → L^q` be a linear map on a finite-dimensional
space whose values vanish for `s < -T`, such that `(ξ, σ) ↦ D_v ξ + ι σ` is bijective. Then, for
large `R`, the operator `(ξ, σ) ↦ (D_{w_R} ξ + (ι σ)(s - R, t), lu (ξ (zu - (R, 0))))` of the data
translated by `R` has a two-sided inverse, of norm bounded independently of `R`.

For `Λ = Unit` this is the uniform invertibility of `ξ ↦ (D_{w_R} ξ, lu (ξ (zu - (R, 0))))` when
`D_v` is bijective. -/
theorem exists_eventually_exists_inverse_coprod_floerSobolevOperator_preglue_comp_sub_prod
    (hq : 2 < q) {T : ℝ} (hι : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι σ z = 0)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} {ζ : W1p V q}
    (hζ : ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u ζ = 0)
    (hlu : lu (continuousValue q ζ zu) ≠ 0) :
    ∃ C : ℝ, ∀ᶠ R in atTop, ∃ S : Lp V q stripMeasure × ℝ →L[ℝ] W1p V q × Λ,
      (((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod
            ((translateLp (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp ι)).prod
        ((pointConstraint q (zu - (R, 0)) lu).comp (ContinuousLinearMap.fst ℝ _ _))).comp S =
          ContinuousLinearMap.id ℝ _ ∧
      S.comp (((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod
            ((translateLp (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp ι)).prod
        ((pointConstraint q (zu - (R, 0)) lu).comp (ContinuousLinearMap.fst ℝ _ _))) =
          ContinuousLinearMap.id ℝ _ ∧
      ‖S‖ ≤ C := by
  have : Nontrivial V := ⟨_, 0, fun h ↦ hlu ((congrArg lu h).trans (map_zero lu))⟩
  have : Nontrivial (Lp V q stripMeasure) := nontrivial_Lp_stripMeasure hqt
  obtain ⟨C, hQ⟩ :=
    ω.exists_eventually_exists_rightInverse_coprod_preglue_comp_sub hJ hH
      hJp hHp hx hxp hu hv hux hdux hvx hdvx hdv hMv hQu hbv hι
  have hF := ω.eventually_finrank_ker_coprod_preglue_comp_sub hqt hJ hH hJp hHp
    hx hxp hu hv hux hdux hvx hdvx hdv hMv hQu hku hbv
  -- The translates of the normalized kernel element nearly invert the condition in the kernel.
  set ζ' := (lu (continuousValue q ζ zu))⁻¹ • ζ with hζ'
  have hu1 : lu (continuousValue q ζ' zu) = 1 := by simp [hζ', hlu]
  set a := fun R ↦ StripSobolev.translate q (testSection V) R ζ'
  have hDa := ω.tendsto_floerSobolevOperator_preglue_comp_sub_translate hqt hJ hH hJp hHp hx hxp hu
    hv hux hdux hvx hdvx hdv (ω.memLp_floerJetCoeff_of_comp_eq_id hQu) hMv (ζ := ζ')
    (by rw [hζ', map_smul, hζ, smul_zero])
  have hℓ (R : ℝ) : pointConstraint q (zu - (R, 0)) lu (a R) = 1 := by
    rw [pointConstraint_apply, continuousValue_translate hq hqt, sub_add_cancel, hu1]
  refine ⟨_, ContinuousLinearMap.eventually_exists_inverse_prod_of_tendsto
    (D := fun R ↦ (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
      (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod
        ((translateLp (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp ι))
    (ℓ := fun R ↦ (pointConstraint q (zu - (R, 0)) lu).comp (ContinuousLinearMap.fst ℝ _ Λ))
    (P := fun R ↦ ContinuousLinearMap.toSpanSingleton ℝ (a R, (0 : Λ))) (m := ‖ζ'‖)
    (L := ‖lu‖ * ‖continuousValue (V := V) q‖) hQ
    ((hQ.and hF).mono fun R ⟨⟨Q, hQ, _⟩, hF⟩ ↦ ?_)
    (.of_forall fun R ↦ ?_) (.of_forall fun R ↦ ?_) ?_ ?_⟩
  · rw [Module.finrank_self]
    exact hF _ fun y ↦ ⟨Q y, DFunLike.congr_fun hQ y⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ..)).trans (norm_pointConstraint_le _ lu))
  · rw [ContinuousLinearMap.norm_toSpanSingleton, Prod.norm_mk, norm_zero, max_eq_left
      (norm_nonneg _)]
    exact (LinearIsometryEquiv.norm_map _ ζ').le
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg _) fun c ↦ ?_) (by simpa only [norm_zero] using hDa.norm)
    simp [a, norm_smul, mul_comm]
  · refine tendsto_const_nhds.congr fun R ↦ Eq.symm ?_
    rw [show ((pointConstraint q (zu - (R, 0)) lu).comp (ContinuousLinearMap.fst ℝ _ _)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (a R, (0 : Λ))) = ContinuousLinearMap.id ℝ ℝ from
        ContinuousLinearMap.ext_ring (by simpa using hℓ R), sub_self, norm_zero]

end Stabilized

omit [FiniteDimensional ℝ V] in
/-- A term which near `(0, σ₀)` is close to `(ξ, σ) ↦ ι σ` stays so, with the same constant, when it
is translated by `R`. -/
private theorem approximatesLinearOn_translate {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {Φ : W1p V q × Λ → Lp V q stripMeasure} {ι : Λ →L[ℝ] Lp V q stripMeasure} {σ₀ : Λ} {c : ℝ≥0}
    {r : ℝ} (hΦ : ApproximatesLinearOn Φ ((0 : W1p V q →L[ℝ] Lp V q stripMeasure).coprod ι)
      (Metric.closedBall (0, σ₀) r) c) (R : ℝ) :
    ApproximatesLinearOn
      (fun y : W1p V q × Λ ↦
        translateLp (-R) (Φ (StripSobolev.translate q (testSection V) R y.1, y.2)))
      ((0 : W1p V q →L[ℝ] Lp V q stripMeasure).coprod
        ((translateLp (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp ι))
      (Metric.closedBall (0, σ₀) r) c := by
  set τ := StripSobolev.translate q (testSection V) R
  have hball {y : W1p V q × Λ} (hy : y ∈ Metric.closedBall ((0 : W1p V q), σ₀) r) :
      (τ y.1, y.2) ∈ Metric.closedBall ((0 : W1p V q), σ₀) r := by
    rw [mem_closedBall_iff_norm, Prod.norm_def] at hy ⊢
    simpa using hy
  intro y hy y' hy'
  have hn : ‖((τ y.1, y.2) : W1p V q × Λ) - (τ y'.1, y'.2)‖ = ‖y - y'‖ := by
    simp [Prod.norm_def, ← map_sub]
  have h := hΦ _ (hball hy) _ (hball hy')
  rw [hn] at h
  rw [← LinearIsometryEquiv.norm_map (translateLp (-R))] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  simp only [map_sub, ContinuousLinearMap.coprod_apply, zero_apply, zero_add]
  rfl

omit [FiniteDimensional ℝ V] in
/-- A strictly differentiable map is as close to its derivative as the Newton iteration with an
inverse of norm at most `A` needs, on a ball so small that an error of `b` times the radius is
admissible as well. -/
private theorem exists_approximatesLinearOn_closedBall_and_mul_le {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Φ : W1p V q × Λ → Lp V q stripMeasure}
    {L : W1p V q × Λ →L[ℝ] Lp V q stripMeasure} {y : W1p V q × Λ}
    (hΦ : HasStrictFDerivAt Φ L y) (A : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ (c : ℝ≥0) (r : ℝ), 0 < r ∧ 4 * A * c ≤ 1 ∧
      ApproximatesLinearOn Φ L (Metric.closedBall y r) c ∧ b * r ≤ c := by
  obtain ⟨c, hc, hAc⟩ := exists_pos_mul_lt one_pos (4 * A)
  obtain ⟨s, hs, hsΦ⟩ := hΦ.approximates_deriv_on_nhds (c := ⟨c, hc.le⟩) (.inr hc)
  obtain ⟨r₁, hr₁, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  obtain ⟨r₂, hr₂, hL⟩ := exists_pos_mul_lt hc b
  exact ⟨⟨c, hc.le⟩, min r₁ r₂, lt_min hr₁ hr₂, hAc.le,
    hsΦ.mono_set ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hrs),
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb).trans hL.le⟩

/-- The Newton iteration for data translated by `R` and a further term translated by `R`: the bounds
on the data `D` and on the further term `Φ` do not depend on `R`. -/
private theorem exists_forall_ae_floer_comp_sub_add_iff_eq_of_inverse_prod (ω : SymplecticForm V)
    (hq : 2 < q) (hqt : q ≠ ∞) (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv)) {C₀ : ℝ} {K L M N : ℝ≥0} (hJC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJ'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hG'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z)))
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    {Φ : W1p V q × Λ → Lp V q stripMeasure} {ι : Λ →L[ℝ] Lp V q stripMeasure} {σ₀ : Λ}
    {A B r : ℝ} {c : ℝ≥0} (hΦ0 : Φ (0, σ₀) = 0)
    (hΦ : ApproximatesLinearOn Φ ((0 : W1p V q →L[ℝ] Lp V q stripMeasure).coprod ι)
      (Metric.closedBall (0, σ₀) r) c) (R : ℝ) {w : ℝ × ℝ → V}
    (hw : AEStronglyMeasurable w stripMeasure) (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    {ℓ : W1p V q →L[ℝ] ℝ} {S : Lp V q stripMeasure × ℝ →L[ℝ] W1p V q × Λ}
    (hS : (((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
        (fun z ↦ Ktv (z - (R, 0))) w).coprod
          ((translateLp (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp ι)).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ _ _))).comp S = ContinuousLinearMap.id ℝ _)
    (hS' : S.comp (((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0)))
        (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) w).coprod
          ((translateLp (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp ι)).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ _ _))) = ContinuousLinearMap.id ℝ _) (hSA : ‖S‖ ≤ A)
    (hM : MemLp (ω.floerOperator (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
      (fun z ↦ Ktv (z - (R, 0))) w) q stripMeasure) (hAc : 4 * A * c ≤ 1)
    (hrc : ‖continuousValue (V := V) q‖ * (2 * K + M * B + N) * r ≤ c)
    (hr : 2 * A * (eLpNorm (ω.floerOperator (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
      (fun z ↦ Ktv (z - (R, 0))) w) q stripMeasure).toReal ≤ r) :
    ∃ y₀ : W1p V q × Λ, ℓ y₀.1 = 0 ∧
      ‖y₀ - (0, σ₀)‖ ≤ 2 * A * (eLpNorm (ω.floerOperator (fun z ↦ Jv (z - (R, 0)))
        (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) w) q stripMeasure).toReal ∧
      ∀ y : W1p V q × Λ, ℓ y.1 = 0 → ‖y - (0, σ₀)‖ ≤ r →
        ((∀ᵐ z ∂stripMeasure,
          fderiv ℝ w z (1, 0) + ((y.1 : Lp (V × V × V) q stripMeasure) z).2.1 +
              Jv (z - (R, 0)) (w z + continuousValue q y.1 z)
                (fderiv ℝ w z (0, 1) + ((y.1 : Lp (V × V × V) q stripMeasure) z).2.2) +
            ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0)) (w z + continuousValue q y.1 z) +
            Φ (StripSobolev.translate q (testSection V) R y.1, y.2) (z - (R, 0)) = 0) ↔
          y = y₀) := by
  have hsh {n : ℕ∞} : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ (p.1 - (R, 0), p.2) := by fun_prop
  have hG0 (z : ℝ × ℝ) : ω.floerZerothOrder (fun z ↦ Jv (z - (R, 0)))
      (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) z =
        ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0)) :=
    funext fun y ↦ by simp only [floerZerothOrder_def]
  obtain ⟨y₀, hy₀, hy₀n, hy₀u⟩ := exists_forall_ae_floer_add_add_iff_eq_of_inverse_prod
    (J := fun z ↦ Jv (z - (R, 0))) (Ks := fun z ↦ Ksv (z - (R, 0)))
    (Kt := fun z ↦ Ktv (z - (R, 0))) hq hqt (hJv.comp hsh) (hKsv.comp hsh) (hKtv.comp hsh) hw hwB
    (fun z ↦ hJC _) (fun z ↦ hJ'K _) (fun z ↦ hJ'L _) (fun z ↦ hG0 z ▸ hG'K _)
    (fun z ↦ hG0 z ▸ hG'L _)
    (Φ := fun y ↦ translateLp (-R) (Φ (StripSobolev.translate q (testSection V) R y.1, y.2)))
    (by simp [hΦ0]) (approximatesLinearOn_translate hΦ R) hS hS' hSA hM hAc hrc hr
  refine ⟨y₀, hy₀, hy₀n, fun y hy hyr ↦ ?_⟩
  rw [← hy₀u y hy hyr]
  refine eventually_congr ?_
  filter_upwards [coeFn_translateLp (-R)
    (Φ (StripSobolev.translate q (testSection V) R y.1, y.2))] with z hz
  rw [hz, hG0, show z + (-R, 0) = z - (R, 0) by ext <;> simp [sub_eq_add_neg]]

/-- **The family glued from a trajectory and a rigid solution of a family of data.** Let
`2 < q < ∞`. Let `u` be a `C³` Floer cylinder of the data `(J_t, 0, H_t)` and `v` a `C¹` Floer
cylinder of data `D = (J_v, K_s, K_t)` that are equal to `(J_t, 0, H_t)` for large `-s`, both of
period one in `t` with bounded `t`-derivatives, converging in `C¹` to the orbit `x` at the
exponential rate `κ > 0`, as `s → ∞` and as `s → -∞`. Let `J_v` and the derivatives in the target
point of `J_v` and of the zeroth-order term be bounded, and these derivatives Lipschitz, uniformly
on the plane. Let `D_u` have a bounded right inverse and a kernel of dimension one, let the jet of
`∂_s u` lie in `L^q`, and let `lu (∂_s u zu) ≠ 0`.

Let `Φ : W^{1,q}(ℝ × S¹, V) × Λ → L^q(ℝ × S¹, V)` be a further term of the equation near `v`, which
depends on a parameter in a finite-dimensional space `Λ`: it vanishes at `(0, σ₀)`, and its strict
derivative there is `(ξ, σ) ↦ ι σ` for a linear map `ι` whose values vanish for `s < -T`. Suppose
that `(ξ, σ) ↦ D_v ξ + ι σ` is bijective; then `v` is a rigid solution of the family of equations.

Then there are `C'` and `r > 0` such that, for every large `R`, there is a pair `(ξ, σ)` with
`lu (ξ (zu - (R, 0))) = 0` and with `‖(ξ, σ - σ₀)‖` at most `C' e^{-κ R}` and at most `r`, which is
the only such pair in the ball of radius `r` for which `w_R + ξ` solves almost everywhere the Floer
equation of the translated data `D(s - R, t)` with the further term
`Φ(ξ(s + R, t), σ)(s - R, t)`. -/
theorem exists_eventually_exists_pointConstraint_eq_zero_ae_floer_add_parameter_preglue_comp_sub
    (ω : SymplecticForm V) (hq : 2 < q) (hqt : q ≠ ∞)
    (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 1 v)
    (huper : ∀ s t, u (s, t + 1) = u (s, t)) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    {B C κ : ℝ} (hκ : 0 < κ)
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    {C₀ : ℝ} {K L M N : ℝ≥0} (hJC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJ'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hG'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z)))
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (huF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z, ω.floerOperator Jv Ksv Ktv v z = 0)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    {Qu : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hku : Module.finrank ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).ker = 1)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {Φ : W1p V q × Λ → Lp V q stripMeasure} {ι : Λ →L[ℝ] Lp V q stripMeasure} {σ₀ : Λ} {T : ℝ}
    (hΦ0 : Φ (0, σ₀) = 0)
    (hΦ : HasStrictFDerivAt Φ ((0 : W1p V q →L[ℝ] Lp V q stripMeasure).coprod ι) (0, σ₀))
    (hι : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι σ z = 0)
    (hbv : Bijective ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι))
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ y₀ : W1p V q × Λ,
      pointConstraint q (zu - (R, 0)) lu y₀.1 = 0 ∧
        ‖y₀ - (0, σ₀)‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖y₀ - (0, σ₀)‖ ≤ r ∧
        ∀ y : W1p V q × Λ, pointConstraint q (zu - (R, 0)) lu y.1 = 0 → ‖y - (0, σ₀)‖ ≤ r →
          ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((y.1 : Lp (V × V × V) q stripMeasure) z).2.1 +
                Jv (z - (R, 0)) (preglue x u v R z + continuousValue q y.1 z)
                  (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((y.1 : Lp (V × V × V) q stripMeasure) z).2.2) +
              ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0))
                (preglue x u v R z + continuousValue q y.1 z) +
              Φ (StripSobolev.translate q (testSection V) R y.1, y.2) (z - (R, 0)) = 0) ↔
            y = y₀) := by
  have : Nontrivial V := ⟨_, 0, fun h ↦ hlu ((congrArg lu h).trans (map_zero lu))⟩
  have : Nontrivial (Lp V q stripMeasure) := nontrivial_Lp_stripMeasure hqt
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  -- The cylindrical data are the data `D` at a large negative `s`, so they are as regular as `D`.
  obtain ⟨hJ', hH', -, -, -⟩ := cylindrical_data_of_eventually_eq hdv
  have hJ := hJ' hJv
  have hH := hH' hKtv
  obtain ⟨hJd, hGd, ⟨hJc, -, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff_uncurry hJv hKsv hKtv
  have hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure :=
    ω.memLp_top_floerJetCoeff hJc hJ'c hG'c hv.continuous.aestronglyMeasurable hJC hJ'K hG'K
      (fun z ↦ hJd z _) (fun z ↦ hGd z _) (fun z ↦ (hX z _).1) (fun z ↦ (hX z _).2)
      (.of_forall hvB)
  obtain ⟨hux, hdux, hvx, hdvx⟩ := ω.tendstoUniformly_atTop_and_atBot_of_exp_bounds hHp hxp huper
    hvper hκ hue hdue hve hdve
  -- The stabilized linearized operators with the condition are uniformly invertible.
  obtain ⟨ζ, hζ, hζ0⟩ := ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hq hqt
    hH hJ hu huper huF (ω.memLp_floerJetCoeff_of_comp_eq_id hQu) hju
  obtain ⟨A, hA⟩ :=
    ω.exists_eventually_exists_inverse_coprod_floerSobolevOperator_preglue_comp_sub_prod hqt hJ hH
      hJp hHp hx hxp hu1 hv hux hdux hvx hdvx hdv hMv hQu hku hbv hq hι (zu := zu) (lu := lu)
      (LinearMap.mem_ker.1 hζ) (by rwa [hζ0])
  obtain ⟨B', hB'⟩ := ω.exists_forall_norm_fderiv_preglue_apply_le (hH.of_le one_le_two) hx hxp
    (hu1.differentiable one_ne_zero) (hv.differentiable one_ne_zero) huB hvB
  obtain ⟨C'', hC''⟩ :=
    ω.exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq
      (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2) hH
      hJ.continuous hx hκ hu.continuous hv.continuous
      (.of_forall fun _ _ _ ↦ hu1.differentiable one_ne_zero _) hue hdue
      (.of_forall fun _ _ _ ↦ hv.differentiable one_ne_zero _) hve hdve
      (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
      (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun z _ ↦ huF z) fun z _ ↦ hvF z
  -- The further term is within `c` of its linearization near `(0, σ₀)`.
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 0)
  obtain ⟨c, r, hr, hAc, hrΦ, hrc⟩ := exists_approximatesLinearOn_closedBall_and_mul_le hΦ (max A 0)
    (b := ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N)) (by positivity)
  refine ⟨2 * max A 0 * C'', r, hr, ?_⟩
  filter_upwards [hA, hC'', (Real.tendsto_const_mul_exp_neg_mul_atTop (2 * max A 0 * C'')
    hκ).eventually (ge_mem_nhds hr)] with R ⟨S, hS, hS', hSn⟩ hF hRr
  obtain ⟨hM, hMn⟩ := hF q Fact.out
  have hE : 2 * max A 0 * (eLpNorm (ω.floerOperator (fun z ↦ Jv (z - (R, 0)))
      (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)) q
        stripMeasure).toReal ≤ 2 * max A 0 * C'' * Real.exp (-(κ * R)) := by
    rw [mul_assoc _ C'']
    gcongr
  obtain ⟨y₀, hy₀, hy₀n, hy₀u⟩ := ω.exists_forall_ae_floer_comp_sub_add_iff_eq_of_inverse_prod hq
    hqt hJv hKsv hKtv hJC hJ'K hJ'L hG'K hG'L hΦ0 hrΦ R
    (differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu1.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero)).continuous.aestronglyMeasurable (hB' R) hS hS'
    (hSn.trans (le_max_left _ _)) hM hAc hrc (hE.trans hRr)
  exact ⟨y₀, hy₀, hy₀n.trans hE, hy₀n.trans (hE.trans hRr), hy₀u⟩

end SymplecticForm

end TauCeti
