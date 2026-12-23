/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Pushforward

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Examples of push-forwards of varifolds

* The dilation `y ↦ 2 y` doubles the mass of every `1`-varifold, although the image of a measure
  under a map has the same mass.
* The orthogonal projection onto the complement of a line `ℝ u` sends a varifold carried by pairs
  with plane `ℝ u` to `0`: it does not leave an atom at the image point.
* For `t ↦ t ^ 2` on the line, the push-forward of the interval `[-1, 1]` is the interval `[0, 1]`
  with multiplicity `2`, so it has mass `2`.
* Properness on the support is needed for finiteness on compact sets: a constant map sends the
  `0`-varifold given by the integers in the line to a point of infinite mass.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Euclidean
open scoped ENNReal

namespace TauCeti.Examples.VarifoldPushforward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Opens E}

/-- The dilation `y ↦ 2 y` doubles the mass of a `1`-varifold. -/
theorem pushforward_two_smul_univ (V : Measure (W × grassmannian ℝ E 1)) :
    pushforward (fun y ↦ (2 : ℝ) • y) ⊤ V univ = 2 * V univ := by
  have h := pushforward_dilation_eq_blowUp V 0 (r := 2⁻¹) (by norm_num)
  simp only [inv_inv, sub_zero] at h
  rw [h, blowUp_apply_univ, pow_one, ENNReal.ofReal_inv_of_pos two_pos, inv_inv]
  simp

omit [BorelSpace E] in
/-- The projection onto the orthogonal complement of the line `P` sends the varifold given by a
measure `μ` with constant plane `P` to `0`. -/
theorem pushforward_projection_eq_zero (μ : Measure W) (P : grassmannian ℝ E 1) :
    pushforward (ContinuousLinearMap.id ℝ E - (P : E →L[ℝ] E)) ⊤ (μ.map fun x ↦ (x, P)) = 0 := by
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (P : E →L[ℝ] E)
  have hP : IsIdempotentElem (P : E →L[ℝ] E) :=
    (grassmannian.isStarProjection P.property).isIdempotentElem
  have hm : Measurable fun x : W ↦ (x, P) := measurable_id.prodMk measurable_const
  refine pushforward_eq_zero_of_not_injOn ?_
  have hL : ¬ InjOn L ((P : E →L[ℝ] E).range : Set E) := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (P : E →L[ℝ] E).range) fun h ↦ by
        have h1 := grassmannian.finrank_range P.property
        rw [h, finrank_bot] at h1
        exact zero_ne_one h1
    obtain ⟨v, rfl⟩ := hw
    refine fun h ↦ hw0 (h ⟨v, rfl⟩ (Submodule.zero_mem _) ?_)
    have h2 : (P : E →L[ℝ] E) ((P : E →L[ℝ] E) v) = (P : E →L[ℝ] E) v := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hP.eq]
    simp [L, h2]
  have hd (y : E) : fderiv ℝ L y = L := L.fderiv
  have hae : ∀ᵐ p ∂μ.map (fun x : W ↦ (x, P)), p.2 = P :=
    (ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd measurable_const)).2
      (.of_forall fun _ ↦ rfl)
  filter_upwards [hae] with p hp
  rw [hp, hd]
  exact hL

/-- The line, as a point of `G(ℝ, 1)`. -/
def line : grassmannian ℝ ℝ 1 := grassmannian.spanLine ℝ 1 one_ne_zero

/-- The interval `[-1, 1]` as a `1`-varifold on the line. -/
def intervalVarifold : Measure ((⊤ : Opens ℝ) × grassmannian ℝ ℝ 1) :=
  (volume.restrict (Icc (-1 : ℝ) 1)).map fun t ↦ (⟨t, Opens.mem_top t⟩, line)

/-- The line is the only `1`-plane of the line. -/
theorem eq_line (P : grassmannian ℝ ℝ 1) : P = line := by
  have h (Q : grassmannian ℝ ℝ 1) : (Q : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    obtain ⟨_, hQ⟩ := grassmannian.eq_starProjection_range Q.property
    have hr : (Q : ℝ →L[ℝ] ℝ).range = ⊤ := Submodule.eq_top_of_finrank_eq
      ((grassmannian.finrank_range Q.property).trans (Module.finrank_self ℝ).symm)
    rw [hQ]
    exact ContinuousLinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.2 (hr ▸ trivial)
  exact Subtype.ext ((h P).trans (h line).symm)

/-- The section `t ↦ (t, line)` is measurable. -/
theorem measurable_mk_line : Measurable fun t : ℝ ↦ ((⟨t, Opens.mem_top t⟩, line) :
    (⊤ : Opens ℝ) × grassmannian ℝ ℝ 1) :=
  measurable_id.subtype_mk.prodMk measurable_const

/-- A `1`-varifold on the line is determined by its weight. -/
theorem map_weight_eq (V : Measure ((⊤ : Opens ℝ) × grassmannian ℝ ℝ 1)) :
    (weight V).map (fun t ↦ (⟨t, Opens.mem_top t⟩, line)) = V := by
  have hw : Measurable fun p : (⊤ : Opens ℝ) × grassmannian ℝ ℝ 1 ↦ (p.1 : ℝ) := by fun_prop
  rw [weight_def, Measure.map_map measurable_mk_line hw]
  refine (congrArg (V.map ·) (funext fun p ↦ ?_)).trans Measure.map_id
  exact Prod.ext rfl (eq_line p.2).symm

/-- On a set `s` where `t ↦ t ^ 2` is injective, the integral of `|2 t|` over the points of `s` that
the map sends into `A` is the length of the part of `A` in the image of `s`. -/
private theorem setLIntegral_abs_two_mul {s A : Set ℝ} (hs : MeasurableSet s) (hA : MeasurableSet A)
    (hinj : InjOn (fun t : ℝ ↦ t ^ 2) s) :
    ∫⁻ t in s, ((fun t : ℝ ↦ t ^ 2) ⁻¹' A).indicator (fun t ↦ ENNReal.ofReal |2 * t|) t =
      volume.restrict ((fun t : ℝ ↦ t ^ 2) '' s) A := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hs (f := fun t : ℝ ↦ t ^ 2)
    (f' := fun t ↦ 2 * t) (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt) hinj
    (A.indicator 1)
  rw [lintegral_indicator_one hA] at h
  rw [h]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ^ 2 ∈ A <;> simp [ht]

/-- The weight of the push-forward of `[-1, 1]` under `t ↦ t ^ 2` is twice the length on
`[0, 1]`. -/
theorem weight_pushforward_sq :
    weight (pushforward (fun t : ℝ ↦ t ^ 2) ⊤ intervalVarifold) =
      (2 : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) 1) := by
  have hf : ContDiff ℝ 1 fun t : ℝ ↦ t ^ 2 := by fun_prop
  have hJ (t : ℝ) : grassmannian.jacobian (fderiv ℝ (fun t : ℝ ↦ t ^ 2) t) line = |2 * t| := by
    have h : fderiv ℝ (fun t : ℝ ↦ t ^ 2) t = (2 * t) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp
    rw [h, grassmannian.jacobian_smul, grassmannian.jacobian_id, mul_one, pow_one]
  have hc := continuous_jacobian_fderiv (W := ⊤) (k := 1) hf.contDiffOn
  -- `[-1, 1]` is the union of `[-1, 0)` and `[0, 1]`, on each of which the map is injective.
  have hpos : (fun t : ℝ ↦ t ^ 2) '' Icc 0 1 = Icc 0 1 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨√y, ⟨Real.sqrt_nonneg y, Real.sqrt_le_one.2 hy.2⟩, Real.sq_sqrt hy.1⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨sq_nonneg t, pow_le_one₀ ht.1 ht.2⟩
  have hneg : (fun t : ℝ ↦ t ^ 2) '' Ico (-1) 0 = Ioc 0 1 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨-√y, ⟨neg_le_neg (Real.sqrt_le_one.2 hy.2),
      neg_neg_of_pos (Real.sqrt_pos.2 hy.1)⟩, by simp [Real.sq_sqrt hy.1.le]⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨sq_pos_of_neg ht.2, by nlinarith [ht.1, ht.2]⟩
  have hd : Disjoint (Ico (-1 : ℝ) 0) (Icc 0 1) :=
    Set.disjoint_left.2 fun t h h' ↦ h.2.not_ge h'.1
  refine Measure.ext fun A hA ↦ ?_
  have hA' : MeasurableSet ((fun t : ℝ ↦ t ^ 2) ⁻¹' A) := hf.continuous.measurable hA
  have hS : MeasurableSet {p : (⊤ : Opens ℝ) × grassmannian ℝ ℝ 1 | (p.1 : ℝ) ^ 2 ∈ A} :=
    (by fun_prop : Measurable fun p : (⊤ : Opens ℝ) × grassmannian ℝ ℝ 1 ↦ (p.1 : ℝ) ^ 2) hA
  rw [weight_pushforward_apply hf.contDiffOn (fun _ _ ↦ Opens.mem_top _) hA, intervalVarifold,
    setLIntegral_map hS hc.measurable.ennreal_ofReal measurable_mk_line, preimage_ofPred_eq]
  simp only [hJ]
  rw [← preimage_ofPred_eq (p := (· ∈ A)) (f := fun t : ℝ ↦ t ^ 2), ofPred_mem_eq,
    ← lintegral_indicator hA', ← Ico_union_Icc_eq_Icc (b := (0 : ℝ)) (by norm_num) zero_le_one,
    lintegral_union measurableSet_Icc hd]
  refine (congrArg₂ (· + ·)
    (setLIntegral_abs_two_mul measurableSet_Ico hA fun a ha b hb h ↦ ?_)
    (setLIntegral_abs_two_mul measurableSet_Icc hA fun a ha b hb h ↦ ?_)).trans ?_
  · nlinarith [ha.2, hb.2, sq_nonneg (a - b), show a ^ 2 = b ^ 2 from h]
  · exact (sq_eq_sq₀ ha.1 hb.1).1 h
  · rw [hneg, hpos, restrict_Ioc_eq_restrict_Icc, ← two_mul, smul_apply, smul_eq_mul]

/-- **Multiplicity**: the push-forward of `[-1, 1]` under `t ↦ t ^ 2` is `[0, 1]` counted twice. -/
theorem pushforward_sq :
    pushforward (fun t : ℝ ↦ t ^ 2) ⊤ intervalVarifold =
      (2 : ℝ≥0∞) • (volume.restrict (Icc (0 : ℝ) 1)).map
        fun t ↦ ((⟨t, Opens.mem_top t⟩, line) : (⊤ : Opens ℝ) × grassmannian ℝ ℝ 1) := by
  rw [← map_weight_eq (pushforward _ _ _), weight_pushforward_sq,
    Measure.map_smul _ measurable_mk_line.aemeasurable]

/-- The push-forward of `[-1, 1]` under `t ↦ t ^ 2` has mass `2`, although `[0, 1]` has
length `1`. -/
theorem weight_pushforward_sq_univ :
    weight (pushforward (fun t : ℝ ↦ t ^ 2) ⊤ intervalVarifold) univ = 2 := by
  simp [weight_pushforward_sq]

/-- The only point of `G(ℝ, 0)`. -/
def point : grassmannian ℝ ℝ 0 := ⟨0, by rw [grassmannian_zero, mem_singleton_iff]⟩

/-- The integers as a `0`-varifold on the line. -/
def integerVarifold : Measure ((⊤ : Opens ℝ) × grassmannian ℝ ℝ 0) :=
  Measure.sum fun n : ℤ ↦ Measure.dirac (⟨n, Opens.mem_top _⟩, point)

/-- A constant map, which is not proper on the integers, sends them to a point of infinite mass. -/
theorem weight_pushforward_const_singleton :
    weight (pushforward (fun _ : ℝ ↦ (0 : ℝ)) ⊤ integerVarifold) {0} = ∞ := by
  have hJ (p : (⊤ : Opens ℝ) × grassmannian ℝ ℝ 0) :
      grassmannian.jacobian (fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) p.1) p.2 = 1 := by
    have : Subsingleton (p.2 : ℝ →L[ℝ] ℝ).range :=
      Module.finrank_zero_iff.1 (grassmannian.finrank_range p.2.property)
    rw [grassmannian.jacobian_def, LinearMap.normDet_of_subsingleton]
  rw [weight_pushforward_apply contDiff_const.contDiffOn (fun _ _ ↦ Opens.mem_top _)
    (measurableSet_singleton _)]
  simp only [hJ, mem_singleton_iff, ofPred_true, Measure.restrict_univ, ENNReal.ofReal_one,
    lintegral_const, one_mul]
  rw [integerVarifold, Measure.sum_apply _ MeasurableSet.univ]
  simp

end TauCeti.Examples.VarifoldPushforward
