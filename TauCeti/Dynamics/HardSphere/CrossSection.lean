/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Total cross section of hard spheres

Integrating the positive normal component against sphere surface measure gives
the speed times the volume of the transverse unit ball.
-/

public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace HardSphere

private theorem integral_crossSection_fiber (a : ℝ) (ha : 0 ≤ a) :
    (∫ t : ℝ, {t | a ^ 2 + t ^ 2 < 1}.indicator (fun t ↦ max t 0) t) =
      (if a < 1 then (1 - a ^ 2) / 2 else 0) := by
  by_cases h : a < 1
  · rw [ite_eq_left h]
    have hA : 0 < 1 - a ^ 2 := by nlinarith
    let R := Real.sqrt (1 - a ^ 2)
    have hR : 0 < R := Real.sqrt_pos.2 hA
    have hR2 : R ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hA.le
    have heq (t : ℝ) :
        {t | a ^ 2 + t ^ 2 < 1}.indicator (fun t ↦ max t 0) t =
          (Ioo 0 R).indicator id t := by
      by_cases ht : 0 < t
      · have hmem : t ∈ {t | a ^ 2 + t ^ 2 < 1} ↔ t ∈ Ioo 0 R := by
          simp only [mem_ofPred_eq, mem_Ioo, ht, true_and]
          rw [← sq_lt_sq₀ ht.le hR.le, hR2]
          constructor <;> intro hh <;> linarith
        by_cases hh : t ∈ Ioo 0 R
        · rw [indicator_of_mem hh, indicator_of_mem (hmem.2 hh), max_eq_left ht.le, id_eq]
        · rw [indicator_of_notMem hh, indicator_of_notMem (mt hmem.1 hh)]
      · have hh : t ∉ Ioo 0 R := fun ht' ↦ ht ht'.1
        rw [indicator_of_notMem hh]
        simp [max_eq_right (le_of_not_gt ht)]
    rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_indicator measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
    -- The integrand left by the indicator comparison is the identity.
    change (∫ t in (0 : ℝ)..R, t) = _
    rw [integral_id, hR2]
    ring
  · rw [ite_eq_right h]
    have hs : {t : ℝ | a ^ 2 + t ^ 2 < 1} = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro t ht
      have hsq : (1 : ℝ) ^ 2 ≤ a ^ 2 := (sq_le_sq₀ zero_le_one ha).2 (le_of_not_gt h)
      exact (not_lt_of_ge (by nlinarith [sq_nonneg t] : 1 ≤ a ^ 2 + t ^ 2)) ht
    simp [hs]

section Product

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasureSpace A] [BorelSpace A]
  [(volume : Measure A).IsAddHaarMeasure]

private theorem integral_crossSection_transverse :
    (∫ y in ball (0 : A) 1, (1 - ‖y‖ ^ 2) / 2) =
      (volume : Measure A).real (ball 0 1) / (Module.finrank ℝ A + 2) := by
  let d : ℝ := Module.finrank ℝ A
  have hd : 0 < d + 2 := by dsimp [d]; positivity
  have hint : IntegrableOn (fun y : A ↦ ‖y‖ ^ 2) (ball 0 1) := by
    refine (?_ : IntegrableOn (fun y : A ↦ ‖y‖ ^ (2 : ℕ)) (closedBall 0 1)).mono_set
      ball_subset_closedBall
    exact (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hp : (∫ y in ball (0 : A) 1, ‖y‖ ^ (2 : ℕ)) =
      d * (volume : Measure A).real (ball 0 1) / (d + 2) := by
    have hdim : 0 ≤ d := by dsimp [d]; positivity
    have hpow := TauCeti.integral_norm_rpow_ball (mu := (volume : Measure A)) (s := 2)
      (by exact (neg_nonpos.2 hdim).trans_lt (by norm_num)) (R := 1) zero_le_one
    simpa only [Real.rpow_two, Real.one_rpow, one_mul, one_div, div_eq_mul_inv] using hpow
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_sub (integrableOn_const measure_ball_lt_top.ne) hint,
    integral_const, hp]
  simp only [smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
  -- Identify the dimension cast with `d` for the scalar simplification.
  change (((volume : Measure A) (ball 0 1)).toReal -
    d * ((volume : Measure A) (ball 0 1)).toReal / (d + 2)) * 2⁻¹ =
    ((volume : Measure A) (ball 0 1)).toReal * (d + 2)⁻¹
  field_simp
  ring

private theorem integral_crossSection_product :
    let D : Set (A × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}
    (∫ p in D, max p.2 0) =
      (volume : Measure A).real (ball 0 1) / (Module.finrank ℝ A + 2) := by
  dsimp only
  let D : Set (A × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}
  have hD : IsOpen D := isOpen_lt
    ((continuous_norm.comp continuous_fst).pow 2 |>.add (continuous_snd.pow 2)) continuous_const
  have hsub : D ⊆ closedBall (0 : A × ℝ) 1 := by
    rintro ⟨y, t⟩ hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    have hsum : ‖y‖ ^ 2 + t ^ 2 < 1 := hp
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hsum, norm_nonneg y]
  have hi : IntegrableOn (fun p : A × ℝ ↦ max p.2 0) D :=
    ((continuous_snd.max continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hsub
  rw [← integral_indicator hD.measurableSet]
  -- Product volume is definitionally the product of the two factor volumes.
  change (∫ p : A × ℝ, D.indicator (fun p ↦ max p.2 0) p ∂volume.prod volume) = _
  rw [integral_prod _ (hi.integrable_indicator hD.measurableSet)]
  have hfiber (y : A) : (fun t : ℝ ↦ D.indicator (fun p ↦ max p.2 0) (y, t)) =
      (fun t : ℝ ↦ {t | ‖y‖ ^ 2 + t ^ 2 < 1}.indicator (fun t ↦ max t 0) t) := rfl
  simp_rw [hfiber, integral_crossSection_fiber _ (norm_nonneg _)]
  rw [← integral_crossSection_transverse (A := A), ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    dsimp only
    by_cases hy : ‖y‖ < 1
    · rw [ite_eq_left hy, indicator_of_mem (mem_ball_zero_iff.2 hy)]
    · rw [ite_eq_right hy, indicator_of_notMem (mt mem_ball_zero_iff.1 hy)]

end Product

local notation "E" => (fun n : ℕ ↦ EuclideanSpace ℝ (Fin n))

private theorem exists_crossSection_coordinates {n : ℕ} (e : E (n + 1)) (he : ‖e‖ = 1) :
    ∃ f : WithLp 2 ((E n) × ℝ) ≃ₗᵢ[ℝ] E (n + 1),
      ∀ p : (E n) × ℝ, ⟪e, f (WithLp.toLp 2 p)⟫ = p.2 := by
  let K : Submodule ℝ (E (n + 1)) := ℝ ∙ e
  have hne : e ≠ 0 := by intro h; simp [h] at he
  have : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp⟩
  let b : OrthonormalBasis (Fin n) ℝ Kᗮ := .fromOrthogonalSpanSingleton n hne
  let l : ℝ ≃ₗᵢ[ℝ] K :=
    { LinearEquiv.toSpanNonzeroSingleton ℝ (E (n + 1)) e hne with
      norm_map' := fun t ↦ by
        have ht := LinearEquiv.toSpanNonzeroSingleton_apply ℝ (E (n + 1)) e hne t
        exact (congrArg norm ht).trans (by
          -- The subspace norm is the ambient norm of the same vector.
          change ‖t • e‖ = ‖t‖
          rw [norm_smul, he, mul_one]) }
  let f := (LinearIsometryEquiv.withLpProdCongr 2 b.repr.symm l).trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ Kᗮ K).trans K.orthogonalDecomposition.symm)
  refine ⟨f, fun ⟨y, t⟩ ↦ ?_⟩
  have horth : ⟪e, (b.repr.symm y : E (n + 1))⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e)
      (b.repr.symm y).property
  have hline : (l t : E (n + 1)) = t • e := by
    exact congrArg Subtype.val (LinearEquiv.toSpanNonzeroSingleton_apply ℝ (E (n + 1)) e hne t)
  simp only [f, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.withLpProdCongr_apply,
    LinearIsometryEquiv.withLpProdComm_apply, Submodule.orthogonalDecomposition_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]
  rw [inner_add_right, hline, horth, add_zero,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  simp

private theorem integral_crossSection_ball {n : ℕ} (e : E (n + 1)) (he : ‖e‖ = 1) :
    (∫ x in ball (0 : E (n + 1)) 1, max ⟪e, x⟫ 0) =
      (volume : Measure (E n)).real (ball 0 1) / (n + 2) := by
  obtain ⟨f, hf⟩ := exists_crossSection_coordinates e he
  let g := (MeasurableEquiv.toLp 2 ((E n) × ℝ)).trans f.toMeasurableEquiv
  have hg : MeasurePreserving g :=
    (WithLp.volume_preserving_toLp (E n) ℝ).trans f.measurePreserving
  have hgf (p : (E n) × ℝ) : g p = f (WithLp.toLp 2 p) := rfl
  have hball (p : (E n) × ℝ) :
      g p ∈ ball (0 : E (n + 1)) 1 ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := by
    rw [hgf, mem_ball_zero_iff, f.norm_map, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [← integral_indicator measurableSet_ball, ← hg.integral_comp']
  have heq (p : (E n) × ℝ) :
      (ball (0 : E (n + 1)) 1).indicator (fun x ↦ max ⟪e, x⟫ 0) (g p) =
        {p : (E n) × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}.indicator (fun p ↦ max p.2 0) p := by
    by_cases hp : g p ∈ ball (0 : E (n + 1)) 1
    · rw [indicator_of_mem hp, indicator_of_mem ((hball p).1 hp), hgf, hf]
    · rw [indicator_of_notMem hp, indicator_of_notMem (mt (hball p).2 hp)]
  rw [integral_congr_ae (Filter.Eventually.of_forall heq)]
  have hD : IsOpen {p : (E n) × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add (continuous_snd.pow 2))
      continuous_const
  rw [integral_indicator hD.measurableSet, integral_crossSection_product]
  simp

private theorem max_smul_zero (a b : ℝ) (ha : 0 ≤ a) :
    max (a * b) 0 = a * max b 0 := by
  rw [mul_max_of_nonneg _ _ ha, mul_zero]

private theorem integral_crossSection_polar {n : ℕ} (e : E (n + 1)) :
    (∫ x in ball (0 : E (n + 1)) 1, max ⟪e, x⟫ 0) =
      (∫ ω : sphere (0 : E (n + 1)) 1, max ⟪e, (ω : E (n + 1))⟫ 0
        ∂(volume : Measure (E (n + 1))).toSphere) / (n + 2) := by
  let I := ∫ ω : sphere (0 : E (n + 1)) 1, max ⟪e, (ω : E (n + 1))⟫ 0
        ∂(volume : Measure (E (n + 1))).toSphere
  have hc : Continuous (fun x ↦ max ⟪e, x⟫ 0) := by fun_prop
  have hi : IntegrableOn (fun x ↦ max ⟪e, x⟫ 0) (ball 0 1) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hi]
  have hrad : ∀ s ∈ Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ (E (n + 1)) - 1) •
      (∫ ω : sphere (0 : E (n + 1)) 1, max ⟪e, s • (ω : E (n + 1))⟫ 0
        ∂(volume : Measure (E (n + 1))).toSphere) = s ^ (n + 1) * I := by
    intro s hs
    have hs0 : 0 ≤ s := (mem_Ioo.1 hs).1.le
    simp only [real_inner_smul_right, max_smul_zero _ _ hs0,
      integral_const_mul, smul_eq_mul, I, finrank_euclideanSpace_fin, Nat.add_sub_cancel, pow_succ]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hrad, integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num
  ring

private theorem integral_crossSection_unit {n : ℕ} (e : E (n + 1)) (he : ‖e‖ = 1) :
    (∫ ω : sphere (0 : E (n + 1)) 1, max ⟪e, (ω : E (n + 1))⟫ 0
      ∂(volume : Measure (E (n + 1))).toSphere) =
      (volume : Measure (E n)).real (ball 0 1) := by
  have h := (integral_crossSection_polar e).symm.trans (integral_crossSection_ball e he)
  exact (div_left_inj₀ (by positivity : (n : ℝ) + 2 ≠ 0)).1 h

/-- The total hard-sphere cross section is the speed times the transverse unit-ball volume. -/
theorem integral_positive_inner_toSphere {d : ℕ} (hd : 0 < d) (k : E d) :
    (∫ ω : sphere (0 : E d) 1, max ⟪k, (ω : E d)⟫ 0
      ∂(volume : Measure (E d)).toSphere) =
      (volume : Measure (E (d - 1))).real (ball 0 1) * ‖k‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  by_cases hk : k = 0
  · simp [hk]
  let e := ‖k‖⁻¹ • k
  have hk0 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hk0]
  have hscale : ‖k‖ • e = k := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hk0, one_smul]
  calc
    _ = ‖k‖ * (∫ ω : sphere (0 : E (n + 1)) 1, max ⟪e, (ω : E (n + 1))⟫ 0
        ∂(volume : Measure (E (n + 1))).toSphere) := by
      conv_lhs => rw [← hscale]
      simp only [real_inner_smul_left, max_smul_zero _ _ (norm_nonneg k),
        integral_const_mul]
    _ = _ := by rw [integral_crossSection_unit e he, mul_comm]

end HardSphere
