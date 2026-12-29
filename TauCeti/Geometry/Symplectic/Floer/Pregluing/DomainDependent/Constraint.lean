/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.NeckConstraint
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.Splitting.Basic
import TauCeti.Analysis.Sobolev.Strip.Glued.Translate
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Gluing a trajectory to a rigid cylinder of domain-dependent data, under a constraint

Let `(V, ω)` be a finite-dimensional symplectic vector space. Let `u` be a Floer cylinder of data
`(J_t, 0, H_t)` that do not depend on `s`, converging to the orbit `x` as `s → ∞`, and let `v` be a
Floer cylinder of data `D = (J_v, K_s, K_t)` on the plane that are equal to `(J_t, 0, H_t)` for
large `-s`, converging to `x` as `s → -∞`. The pre-glued map `w_R = TauCeti.Floer.preglue x u v R`
nearly solves the Floer equation of the translated data `D(s - R, t)`.

Suppose that the linearized operators `D_u` and `D_v` on `W^{1,q}(ℝ × S¹, V)`, `2 < q < ∞`, are
onto, that `D_v` is injective, and that the kernel of `D_u` is one-dimensional; it is then spanned
by `∂_s u`. The data of `u` are invariant under translation in `s` and those of `v` are not, so the
solutions near the maps `w_R` form one family, parametrized by `R`. This file singles out one
solution for each `R` by one real condition, `lu (ξ (zu - (R, 0))) = 0`
(`TauCeti.CylinderSobolev.pointConstraint`), where the functional `lu` does not vanish on
`∂_s u (zu)`. When both cylinders move in families the two conditions
`TauCeti.CylinderSobolev.neckConstraint` play this role.

* `TauCeti.SymplecticForm.`
  `exists_eventually_exists_inverse_floerSobolevOperator_preglue_comp_sub_prod`: for large `R` the
  linearized operator along `w_R` together with the condition is invertible, with an inverse bounded
  independently of `R`.
* `TauCeti.SymplecticForm.`
  `exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_comp_sub`: for large `R`
  exactly one `ξ_R` in a ball of `W^{1,q}` that does not depend on `R` satisfies the condition and
  makes `w_R + ξ_R` a solution, and `ξ_R` tends to zero exponentially as `R → ∞`.

The translates of `∂_s u` are nearly in the kernel of the linearized operator along `w_R`, and the
condition takes the constant value `lu (∂_s u (zu)) ≠ 0` on them. As the kernel along `w_R` is
one-dimensional, this gives the uniform inverse, and the solution comes from the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`.

## References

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
open StripSobolev (jet stripMeasure nontrivial_Lp_stripMeasure)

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
        (StripSobolev.translate q (testSection V) R ζ)) atTop (𝓝 0) := by
  have ha (R : ℝ) : ‖StripSobolev.translate q (testSection V) R ζ‖ ≤ ‖ζ‖ :=
    (LinearIsometryEquiv.norm_map _ ζ).le
  refine ContinuousLinearMap.tendsto_apply_of_tendsto_norm_sub
    (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦
      (ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (q := q)
        (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2) hJ hH hJp hHp hx hxp hu
        hv hux hdux hvx hdvx (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv
        (eventually_forall_lt_zero_comp_sub_eq hdv) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hMu hMv
        (half_pos hε)).mono fun R hR ↦ (Real.norm_of_nonneg
          (ContinuousLinearMap.opNorm_nonneg _)).trans_lt (hR.trans_lt (half_lt_self hε)))
    (.of_forall ha) ?_
  have h := StripSobolev.tendsto_jetOperator_gluedCoeff_translateLp_sub_left hq hMu hMv
    (ζ : Lp (V × V × V) q stripMeasure)
  rw [floerSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hζ
  simpa [hζ] using h

/-- **The linearized operators along the pre-glued maps, with a point condition, are uniformly
invertible.** Let `u` and `v` be `C¹` and converge in `C¹` to the orbit `x`, as `s → ∞` and as
`s → -∞`. Let `D_u` and `D_v` have bounded right inverses, let the kernel of `D_u` have dimension
one and let `D_v` be injective, and let `ζ` be in the kernel of `D_u` with `lu (ζ zu) ≠ 0`. Then,
for large `R`, the operator `ξ ↦ (D_{w_R} ξ, lu (ξ (zu - (R, 0))))` of the data translated by `R`
has a two-sided inverse, of norm bounded independently of `R`. -/
theorem exists_eventually_exists_inverse_floerSobolevOperator_preglue_comp_sub_prod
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
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hku : Module.finrank ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).ker = 1)
    (hkv : (ω.floerSobolevOperator q Jv Ksv Ktv v).ker = ⊥)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} {ζ : W1p V q}
    (hζ : ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u ζ = 0)
    (hlu : lu (continuousValue q ζ zu) ≠ 0) :
    ∃ C : ℝ, ∀ᶠ R in atTop, ∃ S : Lp V q stripMeasure × ℝ →L[ℝ] W1p V q,
      ((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
        (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).prod
          (pointConstraint q (zu - (R, 0)) lu)).comp S = ContinuousLinearMap.id ℝ _ ∧
      S.comp ((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
        (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).prod
          (pointConstraint q (zu - (R, 0)) lu)) = ContinuousLinearMap.id ℝ _ ∧
      ‖S‖ ≤ C := by
  -- The coefficients along `u` and `v` are essentially bounded, since `D_u` and `D_v` are onto.
  have : Nontrivial V := ⟨_, 0, fun h ↦ hlu ((congrArg lu h).trans (map_zero lu))⟩
  have : Nontrivial (Lp V q stripMeasure) := nontrivial_Lp_stripMeasure hqt
  have hMu := ω.memLp_floerJetCoeff_of_comp_eq_id hQu
  have hMv := ω.memLp_floerJetCoeff_of_comp_eq_id hQv
  have : FiniteDimensional ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
    (fun p ↦ H p.2) u).ker := .of_finrank_eq_succ hku
  have : FiniteDimensional ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker := by
    rw [hkv]
    infer_instance
  -- The translates of the normalized kernel element nearly invert the condition in the kernel.
  set ζ' := (lu (continuousValue q ζ zu))⁻¹ • ζ with hζ'
  have hu1 : lu (continuousValue q ζ' zu) = 1 := by simp [hζ', hlu]
  set a := fun R ↦ StripSobolev.translate q (testSection V) R ζ'
  have hDa := ω.tendsto_floerSobolevOperator_preglue_comp_sub_translate hqt hJ hH hJp hHp hx hxp hu
    hv hux hdux hvx hdvx hdv hMu hMv (ζ := ζ') (by rw [hζ', map_smul, hζ, smul_zero])
  have hℓ (R : ℝ) : pointConstraint q (zu - (R, 0)) lu (a R) = 1 := by
    rw [pointConstraint_apply, continuousValue_translate hq hqt, sub_add_cancel, hu1]
  refine ⟨_, ContinuousLinearMap.eventually_exists_inverse_prod_of_tendsto
    (P := fun R ↦ ContinuousLinearMap.toSpanSingleton ℝ (a R)) (m := ‖ζ'‖)
    (ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub hJ hH hJp hHp hx hxp hu
      hv hux hdux hvx hdvx hdv hQu hQv)
    ((ω.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_sub hqt hJ hH
      hJp hHp hx hxp hu hv hux hdux hvx hdvx hdv hMu hMv hQu hQv).mono fun R hR ↦
        ⟨hR.1, by rw [hR.2, hku, hkv]; simp⟩)
    (.of_forall fun R ↦ norm_pointConstraint_le (zu - (R, 0)) lu) (.of_forall fun R ↦ ?_) ?_ ?_⟩
  · rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact (LinearIsometryEquiv.norm_map _ ζ').le
  · have h (R : ℝ) : (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0)))
        (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (a R)) = ContinuousLinearMap.toSpanSingleton ℝ
        (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R) (a R)) := by
      ext
      simp
    simp only [h, ContinuousLinearMap.norm_toSpanSingleton]
    simpa using hDa.norm
  · refine tendsto_const_nhds.congr fun R ↦ Eq.symm ?_
    rw [show (pointConstraint q (zu - (R, 0)) lu).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (a R)) = ContinuousLinearMap.id ℝ ℝ from
        ContinuousLinearMap.ext_ring (by simpa using hℓ R), sub_self, norm_zero]

/-- The Newton iteration at one map `w` under a linear condition `ℓ`: if `(D_w, ℓ)` has a two-sided
inverse of norm at most `A` and the defect of `w` is small, then exactly one `ξ` with `ℓ ξ = 0` and
`‖ξ‖ ≤ r` makes `w + ξ` a weak solution. -/
private theorem exists_forall_ae_floer_add_iff_eq_of_inverse_prod {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ω : SymplecticForm V) (hq : 2 < q) (hqt : q ≠ ∞) {w : ℝ × ℝ → V}
    (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv)) (hw : Continuous w)
    {A B C₀ c r : ℝ} {K L M N : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJ'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hG'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z)))
    {ℓ : W1p V q →L[ℝ] F} {S : Lp V q stripMeasure × F →L[ℝ] W1p V q}
    (hS : ((ω.floerSobolevOperator q Jv Ksv Ktv w).prod ℓ).comp S = ContinuousLinearMap.id ℝ _)
    (hS' : S.comp ((ω.floerSobolevOperator q Jv Ksv Ktv w).prod ℓ) = ContinuousLinearMap.id ℝ _)
    (hSA : ‖S‖ ≤ A) (hF : MemLp (ω.floerOperator Jv Ksv Ktv w) q stripMeasure)
    (hFc : (eLpNorm (ω.floerOperator Jv Ksv Ktv w) q stripMeasure).toReal ≤ c)
    (h₁ : 2 * A ^ 2 * (‖continuousValue (V := V) q‖ * (2 * K + M * B + N)) * c < 1)
    (h₂ : 2 * A * c ≤ r) (h₃ : A * (‖continuousValue (V := V) q‖ * (2 * K + M * B + N)) * r < 1) :
    ∃ ξ : W1p V q, ℓ ξ = 0 ∧ ‖ξ‖ ≤ 2 * A * c ∧ ∀ η : W1p V q, ℓ η = 0 → ‖η‖ ≤ r →
      ((∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
            Jv z (w z + continuousValue q η z)
              (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) q stripMeasure) z).2.2) +
          ω.floerZerothOrder Jv Ksv Ktv z (w z + continuousValue q η z) = 0) ↔ η = ξ) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hwB 0)
  have hA : 0 ≤ A := (ContinuousLinearMap.opNorm_nonneg S).trans hSA
  have hr : 0 ≤ r := (mul_nonneg (by positivity) (ENNReal.toReal_nonneg.trans hFc)).trans h₂
  -- The data and their derivatives are continuous.
  have hJd (z : ℝ × ℝ) (y : V) : HasFDerivAt (Jv z) (fderiv ℝ (Jv z) y) y :=
    (hJv.contDiffAt.uncurry_left.differentiableAt one_ne_zero).hasFDerivAt
  have hGd (z : ℝ × ℝ) (y : V) : HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z)
      (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y) y :=
    ((ω.contDiff_uncurry_floerZerothOrder (n := 1) hJv hKsv
      hKtv).contDiffAt.uncurry_left.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ :=
    ω.continuous_uncurry_floerData_and_differentiableAt_hamiltonianVectorField_of_contDiff
      (ℓ := 1) le_rfl hJv hKsv hKtv hJd hGd
  obtain ⟨Q, hQ, hQr, hQn⟩ := ContinuousLinearMap.exists_comp_eq_id_range_eq_ker_norm_le hS hS' hSA
  obtain ⟨ξ, hξQ, hξn, hξF⟩ := exists_mem_range_norm_le_ae_floer_add hq hqt hJc hGc hJ'c hG'c
    hw.aestronglyMeasurable hwB hJC hJd hJ'K hJ'L hGd hG'K hG'L (fun z ↦ (hX z _).1)
    (fun z ↦ (hX z _).2) hQ hF (lt_of_le_of_lt (by gcongr) h₁)
  replace hξn : ‖ξ‖ ≤ 2 * A * c := hξn.trans (by gcongr)
  have hξ0 : ℓ ξ = 0 := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker, ← hQr]
    exact hξQ
  refine ⟨ξ, hξ0, hξn, fun η hη hηr ↦ ⟨fun hηF ↦ ?_, fun h ↦ h ▸ hξF⟩⟩
  have h := one_sub_mul_norm_sub_le_mul_norm_of_ae_floer_add_of_comp_prod_eq_id hq hqt hJc hGc hJ'c
    hG'c hw.aestronglyMeasurable hwB hJC hJd hJ'K hJ'L hGd hG'K hG'L (fun z ↦ (hX z _).1)
    (fun z ↦ (hX z _).2) hS' hηr (hξn.trans h₂) hηF hξF
  rw [map_sub, hη, hξ0, sub_zero, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h
    (sub_pos.2 (lt_of_le_of_lt (by gcongr) h₃))))

/-- **The family glued from a trajectory and a rigid cylinder of domain-dependent data.** Let
`2 < q < ∞`. Let `u` be a `C³` Floer cylinder of the data `(J_t, 0, H_t)` and `v` a `C¹` Floer
cylinder of data `D = (J_v, K_s, K_t)` that are equal to `(J_t, 0, H_t)` for large `-s`, both of
period one in `t` with bounded `t`-derivatives, converging in `C¹` to the orbit `x` at the
exponential rate `κ > 0`, as `s → ∞` and as `s → -∞`. Let `J_v` and the derivatives in the target
point of `J_v` and of the zeroth-order term be bounded, and these derivatives Lipschitz, uniformly
on the plane. Let `D_u` and `D_v` have bounded right inverses, let the kernel of `D_u` have
dimension one and let `D_v` be injective, let the jet of `∂_s u` lie in `L^q`, and let
`lu (∂_s u zu) ≠ 0`.

Then there are `C'` and `r > 0` such that, for every large `R`, there is `ξ ∈ W^{1,q}(ℝ × S¹, V)`
with `lu (ξ (zu - (R, 0))) = 0`, `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r`, which is the only `η` with
`lu (η (zu - (R, 0))) = 0` and `‖η‖ ≤ r` for which `w_R + η` solves the Floer equation of the
translated data `D(s - R, t)` almost everywhere. -/
theorem exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_comp_sub
    (ω : SymplecticForm V) (hq : 2 < q) (hqt : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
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
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hku : Module.finrank ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).ker = 1)
    (hkv : (ω.floerSobolevOperator q Jv Ksv Ktv v).ker = ⊥)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ ξ : W1p V q,
      pointConstraint q (zu - (R, 0)) lu ξ = 0 ∧ ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
        ‖ξ‖ ≤ r ∧ ∀ η : W1p V q, pointConstraint q (zu - (R, 0)) lu η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
                Jv (z - (R, 0)) (preglue x u v R z + continuousValue q η z)
                  (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((η : Lp (V × V × V) q stripMeasure) z).2.2) +
              ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0))
                (preglue x u v R z + continuousValue q η z) = 0) ↔ η = ξ) := by
  have : Nontrivial V := ⟨_, 0, fun h ↦ hlu ((congrArg lu h).trans (map_zero lu))⟩
  have : Nontrivial (Lp V q stripMeasure) := nontrivial_Lp_stripMeasure hqt
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  obtain ⟨hux, hdux, hvx, hdvx⟩ := ω.tendstoUniformly_atTop_and_atBot_of_exp_bounds hHp hxp huper
    hvper hκ hue hdue hve hdve
  -- The linearized operators with the condition are uniformly invertible.
  obtain ⟨ζ, hζ, hζ0⟩ := ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hq hqt
    hH hJ hu huper huF (ω.memLp_floerJetCoeff_of_comp_eq_id hQu) hju
  obtain ⟨A, hA⟩ := ω.exists_eventually_exists_inverse_floerSobolevOperator_preglue_comp_sub_prod hq
    hqt hJ hH hJp hHp hx hxp hu1 hv hux hdux hvx hdvx hdv hQu hQv hku hkv (zu := zu) (lu := lu)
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
  -- The uniform constants of the Newton step.
  set Λ := ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N)
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 0)
  set A' := max A 0
  set r := 1 / (A' * Λ + 1) with hr
  have hr₁ : A' * Λ * r < 1 := by
    rw [hr, mul_one_div, div_lt_one (by positivity)]
    linarith
  have h₁ := Real.tendsto_const_mul_exp_neg_mul_atTop (2 * A' ^ 2 * Λ * C'') hκ
  have h₂ := Real.tendsto_const_mul_exp_neg_mul_atTop (2 * A' * C'') hκ
  refine ⟨2 * A' * C'', r, by positivity, ?_⟩
  filter_upwards [hA, hC'', h₁.eventually (gt_mem_nhds one_pos),
    h₂.eventually (gt_mem_nhds (by positivity : 0 < r))] with R ⟨S, hS, hS', hSn⟩ hF hR₁ hR₂
  obtain ⟨hM, hMn⟩ := hF q Fact.out
  have hsh {n : ℕ∞} : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ (p.1 - (R, 0), p.2) := by fun_prop
  have hG0 (z : ℝ × ℝ) : ω.floerZerothOrder (fun z ↦ Jv (z - (R, 0)))
      (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) z =
        ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0)) :=
    funext fun y ↦ by simp only [floerZerothOrder_def]
  obtain ⟨ξ, hξ0, hξn, hξ⟩ := ω.exists_forall_ae_floer_add_iff_eq_of_inverse_prod
    (Jv := fun z ↦ Jv (z - (R, 0))) (Ksv := fun z ↦ Ksv (z - (R, 0)))
    (Ktv := fun z ↦ Ktv (z - (R, 0))) hq hqt (hJv.comp hsh) (hKsv.comp hsh) (hKtv.comp hsh)
    (differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu1.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero)).continuous (hB' R) (fun z ↦ hJC _) (fun z ↦ hJ'K _)
    (fun z ↦ hJ'L _) (fun z ↦ hG0 z ▸ hG'K _) (fun z ↦ hG0 z ▸ hG'L _) hS hS'
    (hSn.trans (le_max_left _ _)) hM hMn (by rw [← mul_assoc]; exact hR₁)
    (by rw [← mul_assoc]; exact hR₂.le) hr₁
  exact ⟨ξ, hξ0, by simpa only [mul_assoc] using hξn,
    hξn.trans (by rw [← mul_assoc]; exact hR₂.le), by simpa only [hG0] using hξ⟩

end SymplecticForm

end TauCeti
