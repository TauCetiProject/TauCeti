/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summing operators with two exponents

The extended `(q,p)`-summing gauge bounds the strong `ℓ^q` norm of the image of a finite
tuple by its weak `ℓᵖ` norm. The output exponent comes first. On the diagonal this is
`ContinuousLinearMap.summingENorm`.

We prove the finite-tuple characterization, attainment of finite best bounds, the two-sided
ideal inequality, and the sharp rank-one value when `p ≤ q`. Repetition shows that every
nonzero operator has infinite gauge when `q < p`. A space with real-sign Rademacher cotype `q`
at moment two makes every operator into it `(q,1)`-summing, with the cotype constant
times the operator norm. These bounds are inputs to domination and factorization results.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, §7.2, pp. 74–75.

The gauge construction and ideal estimates extend the diagonal construction in
`ContinuousLinearMap.summingENorm`.
-/

public section

noncomputable section

open TauCeti
open scoped ENNReal NNReal

namespace ContinuousLinearMap

section NormedField

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)]

/-- The extended `(q,p)`-summing gauge is the supremum of strong image `ℓ^q` norms divided
by weak domain `ℓᵖ` norms. A finite value is the least admissible multiplier on finite tuples.
The output exponent is the first argument. -/
def mixedSummingENorm (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E),
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)

/-- The finite-ratio formula for the two-exponent summing gauge. -/
theorem mixedSummingENorm_def (T : E →L[𝕜] F) :
    T.mixedSummingENorm q p = ⨆ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ /
        ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := (rfl)

/-- Equal exponents recover the existing absolutely summing gauge. -/
@[simp]
theorem mixedSummingENorm_self (T : E →L[𝕜] F) :
    T.mixedSummingENorm p p = T.summingENorm p := by
  rw [mixedSummingENorm_def, summingENorm_def]

variable {q p}

/-- Every finite ratio bounds the gauge from below. -/
theorem enorm_toLp_div_le_mixedSummingENorm (T : E →L[𝕜] F) {n : ℕ} (x : Fin n → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ / ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) ≤
      T.mixedSummingENorm q p :=
  le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ /
      ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)) n x

/-- A finite constant bounds the gauge exactly when it bounds all finite-tuple tests. -/
theorem mixedSummingENorm_le_iff {T : E →L[𝕜] F} {C : ℝ≥0∞} (hC : C ≠ ∞) :
    T.mixedSummingENorm q p ≤ C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ ≤
        C * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  simp only [mixedSummingENorm_def, iSup_le_iff]
  exact forall₂_congr fun n x ↦
    ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)

/-- The real-valued finite-tuple characterization of a summing bound. -/
theorem mixedSummingENorm_le_ofReal_iff {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    T.mixedSummingENorm q p ≤ ENNReal.ofReal C ↔ ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ ≤ C * weakLpNorm (𝕜 := 𝕜) p x := by
  rw [mixedSummingENorm_le_iff ENNReal.ofReal_ne_top]
  refine forall₂_congr fun n x ↦ ?_
  rw [← ENNReal.ofReal_mul hC, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (apply_nonneg _ _))]

/-- A finite gauge is an admissible multiplier for tuples on any finite index type. -/
theorem enorm_toLp_le_mixedSummingENorm_mul_of_ne_top {T : E →L[𝕜] F}
    (hT : T.mixedSummingENorm q p ≠ ∞) {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ ≤
      T.mixedSummingENorm q p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  let e := Fintype.equivFin ι
  have h := (mixedSummingENorm_le_iff hT).1 le_rfl _ (x ∘ e.symm)
  have hn : ‖WithLp.toLp q (fun i ↦ T ((x ∘ e.symm) i))‖ₑ =
      ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg _ (PiLp.norm_toLp_comp_equiv e.symm fun i ↦ T (x i))
  rwa [weakLpNorm_comp_equiv, hn] at h

/-- An operator of zero seminorm has zero summing gauge. -/
theorem mixedSummingENorm_eq_zero_of_norm_eq_zero {T : E →L[𝕜] F} (hT : ‖T‖ = 0) :
    T.mixedSummingENorm q p = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero, mixedSummingENorm_le_ofReal_iff le_rfl]
  intro n x
  simpa [hT] using PiLp.norm_toLp_comp_le (p := q) T.le_opNorm x

/-- The zero operator has zero summing gauge. -/
@[simp]
theorem mixedSummingENorm_zero : (0 : E →L[𝕜] F).mixedSummingENorm q p = 0 :=
  mixedSummingENorm_eq_zero_of_norm_eq_zero norm_zero

/-- Scalar multiplication scales the gauge by the modulus of the scalar. -/
@[simp]
theorem mixedSummingENorm_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).mixedSummingENorm q p = ‖c‖ₑ * T.mixedSummingENorm q p := by
  have h (n : ℕ) (x : Fin n → E) :
      ‖WithLp.toLp q (fun i ↦ (c • T) (x i))‖ₑ =
        ‖c‖ₑ * ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ := by
    simp only [smul_apply, ← Pi.smul_def, WithLp.toLp_smul, eNorm_smul]
  simp only [mixedSummingENorm_def, h, mul_div_assoc, ENNReal.mul_iSup]

/-- The two-exponent summing gauge is subadditive. -/
theorem mixedSummingENorm_add_le (S T : E →L[𝕜] F) :
    (S + T).mixedSummingENorm q p ≤ S.mixedSummingENorm q p + T.mixedSummingENorm q p := by
  refine iSup₂_le fun n x ↦ ?_
  have hle : ‖WithLp.toLp q (fun i ↦ (S + T) (x i))‖ₑ ≤
      ‖WithLp.toLp q (fun i ↦ S (x i))‖ₑ + ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ := by
    have hadd : WithLp.toLp q (fun i ↦ (S + T) (x i)) =
        WithLp.toLp q (fun i ↦ S (x i)) + WithLp.toLp q (fun i ↦ T (x i)) := by
      ext i
      simp
    rw [hadd]
    exact eNorm_add_le _ _
  calc
    _ ≤ (‖WithLp.toLp q (fun i ↦ S (x i))‖ₑ + ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ) /
        ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by gcongr
    _ = _ := ENNReal.add_div
    _ ≤ S.mixedSummingENorm q p + T.mixedSummingENorm q p :=
      add_le_add (S.enorm_toLp_div_le_mixedSummingENorm x) (T.enorm_toLp_div_le_mixedSummingENorm x)

/-- Postcomposition costs at most the norm of the postcomposing operator. -/
theorem mixedSummingENorm_comp_left_le (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).mixedSummingENorm q p ≤ ‖A‖ₑ * T.mixedSummingENorm q p := by
  refine iSup₂_le fun n x ↦ ?_
  have hle : ‖WithLp.toLp q (fun i ↦ (A ∘L T) (x i))‖ₑ ≤
      ‖A‖ₑ * ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (PiLp.norm_toLp_comp_le A.le_opNorm fun i ↦ T (x i))
  calc
    _ ≤ ‖A‖ₑ * ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ /
        ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by gcongr
    _ ≤ ‖A‖ₑ * T.mixedSummingENorm q p := by
      rw [mul_div_assoc]
      gcongr
      exact T.enorm_toLp_div_le_mixedSummingENorm x

/-- Precomposition costs at most the norm of the precomposing operator. -/
theorem mixedSummingENorm_comp_right_le (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).mixedSummingENorm q p ≤ T.mixedSummingENorm q p * ‖B‖ₑ := by
  rcases eq_or_ne (T.mixedSummingENorm q p) ∞ with hT | hT
  · rcases eq_or_ne ‖B‖ₑ 0 with hB | hB
    · have hB' : ‖B‖ = 0 := by simpa using congrArg ENNReal.toReal hB
      have hTB : ‖T ∘L B‖ = 0 :=
        le_antisymm ((opNorm_comp_le T B).trans (by simp [hB'])) (norm_nonneg _)
      simp [mixedSummingENorm_eq_zero_of_norm_eq_zero hTB]
    · simp [hT, ENNReal.top_mul hB]
  · rw [mixedSummingENorm_le_iff (ENNReal.mul_ne_top hT eNorm_ne_top)]
    intro n x
    calc
      _ ≤ T.mixedSummingENorm q p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p (B ∘ x)) :=
        enorm_toLp_le_mixedSummingENorm_mul_of_ne_top hT (B ∘ x)
      _ ≤ T.mixedSummingENorm q p * (‖B‖ₑ * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x)) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        gcongr
        exact weakLpNorm_comp_le p B x
      _ = _ := (mul_assoc _ _ _).symm

/-- The two-sided ideal inequality for the `(q,p)`-summing gauge. -/
theorem mixedSummingENorm_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (A ∘L T ∘L B).mixedSummingENorm q p ≤ ‖A‖ₑ * T.mixedSummingENorm q p * ‖B‖ₑ :=
  calc
    _ ≤ ‖A‖ₑ * (T ∘L B).mixedSummingENorm q p := mixedSummingENorm_comp_left_le A (T ∘L B)
    _ ≤ ‖A‖ₑ * (T.mixedSummingENorm q p * ‖B‖ₑ) := by
      gcongr
      exact mixedSummingENorm_comp_right_le T B
    _ = _ := (mul_assoc _ _ _).symm

/-- The mixed summing gauge dominates the operator norm, by testing one-coordinate tuples. -/
theorem enorm_le_mixedSummingENorm (T : E →L[𝕜] F) : ‖T‖ₑ ≤ T.mixedSummingENorm q p := by
  refine T.opENorm_le_bound fun v ↦ ?_
  rcases eq_or_ne ‖v‖ₑ 0 with hv | hv
  · simpa [hv] using T.le_opENorm v
  have hT : (fun i ↦ T ((Pi.single 0 v : Fin 1 → E) i)) = Pi.single 0 (T v) :=
    funext fun i ↦ Pi.apply_single (fun _ ↦ ⇑T) (fun _ ↦ map_zero T) 0 v i
  have hw : ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p (Pi.single (0 : Fin 1) v)) ≤ ‖v‖ₑ := by
    simpa [PiLp.toLp_single, PiLp.norm_single] using
      ENNReal.ofReal_le_ofReal (weakLpNorm_le_norm (𝕜 := 𝕜) p (Pi.single (0 : Fin 1) v))
  have h := T.enorm_toLp_div_le_mixedSummingENorm (q := q) (p := p) (Pi.single (0 : Fin 1) v)
  rw [hT, PiLp.toLp_single, ← ofReal_norm, PiLp.norm_single, ofReal_norm] at h
  rw [← ENNReal.div_le_iff_le_mul (Or.inl hv) (Or.inl eNorm_ne_top)]
  exact (ENNReal.div_le_div_left hw _).trans h

/-- When the output exponent is at least the input exponent, rank-one operators attain
the smallest possible summing gauge, their operator norm. -/
@[simp]
theorem mixedSummingENorm_smulRight (hpq : p ≤ q) (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).mixedSummingENorm q p = ‖f‖ₑ * ‖y‖ₑ := by
  refine le_antisymm ?_ ?_
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      mixedSummingENorm_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro n x
    simp only [smulRight_apply]
    rw [PiLp.norm_toLp_smul_const (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne']
    calc
      _ ≤ ‖WithLp.toLp p (fun i ↦ f (x i))‖ * ‖y‖ := by
        gcongr
        exact PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp p (fun i ↦ f (x i)))
          (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hpq
      _ ≤ (weakLpNorm (𝕜 := 𝕜) p x * ‖f‖) * ‖y‖ := by
        gcongr
        exact norm_eval_le_weakLpNorm p x f
      _ = _ := by ring
  · calc
      ‖f‖ₑ * ‖y‖ₑ = ‖f.smulRight y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_smulRight_apply,
          ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ _ := enorm_le_mixedSummingENorm _

/-- The finite best constant bounds the strong image norm in real-valued form. -/
theorem norm_toLp_le_toReal_mixedSummingENorm_mul {T : E →L[𝕜] F}
    (hT : T.mixedSummingENorm q p ≠ ∞) {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ ≤
      (T.mixedSummingENorm q p).toReal * weakLpNorm (𝕜 := 𝕜) p x := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top)
    (enorm_toLp_le_mixedSummingENorm_mul_of_ne_top hT x)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (apply_nonneg _ _), toReal_eNorm] at h

/-- Repeating a vector rules out a finite `(q,p)`-summing bound for a nonzero operator
when the output exponent is smaller than the input exponent. -/
theorem mixedSummingENorm_eq_top_of_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : T ≠ 0) (hqp : q < p) : T.mixedSummingENorm q p = ∞ := by
  by_contra hfin
  obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
    by_contra! h
    exact hT (by ext v; exact h v)
  have hvnorm : 0 < ‖T v‖ := norm_pos_iff.mpr hv
  have key : (q⁻¹).toReal ≤ (p⁻¹).toReal := le_of_forall_rpow_le_mul_rpow
      (C := (T.mixedSummingENorm q p).toReal * ‖v‖ / ‖T v‖) fun n ↦ by
    have hn : ‖WithLp.toLp q (Function.const (Fin (n + 1)) (T v))‖ ≤
        (T.mixedSummingENorm q p).toReal *
          ‖WithLp.toLp p (Function.const (Fin (n + 1)) v)‖ :=
      (norm_toLp_le_toReal_mixedSummingENorm_mul hfin (Function.const _ v)).trans
        (mul_le_mul_of_nonneg_left (weakLpNorm_le_norm p _) ENNReal.toReal_nonneg)
    rw [PiLp.norm_toLp_const', PiLp.norm_toLp_const'] at hn
    have hn' : ((n : ℝ) + 1) ^ (q⁻¹).toReal * ‖T v‖ ≤
        (T.mixedSummingENorm q p).toReal * (((n : ℝ) + 1) ^ (p⁻¹).toReal * ‖v‖) := by
      simpa [one_div] using hn
    rw [div_mul_eq_mul_div, le_div_iff₀ hvnorm]
    exact hn'.trans_eq (by ring)
  have hp : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le Fact.out).ne'
  have hq : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le Fact.out).ne'
  exact hqp.not_ge (ENNReal.inv_le_inv.mp ((ENNReal.toReal_le_toReal hq hp).mp key))

end NormedField

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

/-- Over real or complex scalars, the best multiplier bounds every finite-tuple test
even when it is infinite. A tuple of weak norm zero has zero image norm. -/
theorem enorm_toLp_le_mixedSummingENorm_mul (T : E →L[𝕜] F)
    {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ ≤
      T.mixedSummingENorm q p * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) p x) := by
  rcases eq_or_ne (T.mixedSummingENorm q p) ∞ with hT | hT
  · rcases eq_or_ne (weakLpNorm (𝕜 := 𝕜) p x) 0 with hx | hx
    · have hnorm : ‖WithLp.toLp q (fun i ↦ T (x i))‖ = 0 := by
        apply norm_toLp_eq_zero_of_weakLpNorm_eq_zero (p := q) T
        have hxi (i : ι) : ‖x i‖ = 0 :=
          le_antisymm (hx ▸ norm_le_weakLpNorm p x i) (norm_nonneg _)
        exact le_antisymm ((weakLpNorm_le_norm q x).trans
          (le_of_eq (PiLp.norm_eq_zero_of_forall_norm_eq_zero hxi))) (apply_nonneg _ _)
      simp [← ofReal_norm, hnorm]
    · rw [hT, ENNReal.top_mul (ENNReal.ofReal_pos.2 ((apply_nonneg _ _).lt_of_ne' hx)).ne']
      exact le_top
  · exact enorm_toLp_le_mixedSummingENorm_mul_of_ne_top hT x

end RCLike

section Cotype

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {C : ℝ≥0}

/-- Rademacher cotype at moment two makes every operator into the space `(q,1)`-summing.
The bound is the cotype constant times the operator norm. -/
theorem mixedSummingENorm_le_of_hasCotype (T : E →L[𝕜] F) (hF : HasCotype F q C) :
    T.mixedSummingENorm q 1 ≤ C * ‖T‖ₑ := by
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    mixedSummingENorm_le_ofReal_iff (mul_nonneg C.coe_nonneg (norm_nonneg _))]
  intro n x
  have hx : rademacherSecondMoment x ≤ weakLpNorm (𝕜 := 𝕜) 1 x := by
    apply rademacherSecondMoment_le_of_sq_le (apply_nonneg _ _)
    apply Finset.expect_le Finset.univ_nonempty
    intro ε _
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := norm_sum_smul_le_weakLpNorm_one (𝕜 := 𝕜) x
      (c := fun i ↦ ((ε i : ℤ) : 𝕜)) (fun i ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h])
    simpa only [Int.cast_smul_eq_zsmul, Units.smul_def] using h
  calc
    _ ≤ C * rademacherSecondMoment (fun i ↦ T (x i)) := hF.norm_toLp_le _
    _ ≤ C * (‖T‖ * rademacherSecondMoment x) := by
      gcongr
      exact rademacherSecondMoment_map_le T T.le_opNorm x
    _ ≤ C * (‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 x) := by gcongr
    _ = _ := by ring

end Cotype

end ContinuousLinearMap
