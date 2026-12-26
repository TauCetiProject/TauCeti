/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.NumberTheory.Padics.Distribution.Convolution
public import TauCeti.NumberTheory.Padics.Measure.Weight
import TauCeti.NumberTheory.Padics.AddChar.Basic

/-!
# Twisting locally analytic functions and distributions by additive characters

For `t` with `‖t‖ < 1` in a complete ultrametric normed `ℚ_p`-algebra, the additive character
`χ_t(x) = (1 + t) ^ x` of `ℤ_p` is locally analytic: for `‖t‖ < r_h` it is the evaluation of the
coefficient vector `TauCeti.AnalyticStage.addCharExpansion p h t` of the analytic stage `LA_h`,
and `r_h → 1`. This file multiplies locally analytic functions by `χ_t`, and dually twists
locally analytic distributions by `χ_t`: `(χ_t μ)(f) = μ(χ_t f)`.

Multiplying by the expansion of `χ_t` at a level `k` where `χ_t` is analytic (the stage product
`TauCeti.AnalyticStage.smulLeft`, by Cauchy products on each disc), after re-expanding a vector of
level `h ≤ k` to level `k`, gives multiplication by `χ_t` on the locally analytic
functions, `TauCeti.LocallyAnalytic.mulAddChar t ht`. Its values do not depend on the chosen
level (`mulAddChar_ofStage`), since a locally analytic function with coefficients in a
`ℚ_p`-module is determined by its evaluation.

Its transpose is the twist `TauCeti.LocallyAnalyticDistribution.mulAddChar t ht` of
distributions. On a stage, it is the restriction of `μ` to a level `k` where `χ_t` is analytic
composed with the multiplication by the expansion of `χ_t`, so it bounds the stage seminorm of
level `h` by that of level `k`. It extends the measure weighted by `χ_t`
(`mulAddChar_ofMeasure`), and it multiplies the point mass `δ_x` by `χ_t(x)`. Its effect on Amice
transforms is in `TauCeti.NumberTheory.Padics.Distribution.Amice.Mul.AddChar`.

## Main definitions

* `TauCeti.LocallyAnalytic.mulAddChar t ht`: multiplication by `χ_t` on `LA(ℤ_p, R)`.
* `TauCeti.LocallyAnalyticDistribution.mulAddChar t ht`: the twist `μ ↦ χ_t μ` of distributions.

## Main results

* `TauCeti.LocallyAnalytic.eval_mulAddChar`: `χ_t f` evaluates to `x ↦ χ_t(x) f(x)`.
* `TauCeti.LocallyAnalytic.mulAddChar_ofStage`: `χ_t f` is computed on every stage where `χ_t`
  is analytic.
* `TauCeti.LocallyAnalytic.mulAddChar_mulAddChar`,
  `TauCeti.LocallyAnalyticDistribution.mulAddChar_mulAddChar`: twisting by `χ_t` after `χ_w` is
  twisting by `χ_t χ_w = χ_{(1 + t)(1 + w) - 1}`.
* `TauCeti.LocallyAnalyticDistribution.stage_mulAddChar`,
  `TauCeti.LocallyAnalyticDistribution.stageSeminorm_mulAddChar_le`: the stages and stage
  seminorms of a twist.
* `TauCeti.LocallyAnalyticDistribution.mulAddChar_ofMeasure`,
  `TauCeti.LocallyAnalyticDistribution.mulAddChar_dirac`: compatibility with measures and point
  masses.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.4.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Multiplication of locally analytic functions by a character -/

namespace LocallyAnalytic

open AnalyticStage

/-- A chosen level `k` with `r < r_k`, used to define `mulAddChar`. -/
private noncomputable def addCharLevel {r : ℝ} (hr : r < 1) : ℕ :=
  (exists_lt_amiceRadius (p := p) hr).choose

private theorem lt_amiceRadius_max {r : ℝ} (hr : r < 1) (h : ℕ) :
    r < amiceRadius p (max h (addCharLevel (p := p) hr)) :=
  (exists_lt_amiceRadius hr).choose_spec.trans_le
    (strictMono_amiceRadius.monotone (le_max_right _ _))

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [Module ℚ_[p] R] [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]

/-- Multiplication by `χ_t` from the stage of level `h` to a stage of level `k ≥ h` at which
`χ_t` is analytic: re-expansion to level `k` followed by multiplication by the expansion of
`χ_t`. -/
private noncomputable def stageMulAddChar {t : R} {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) : AnalyticStage p h R →L[R] AnalyticStage p k R :=
  smulLeft R (addCharExpansion p k t hk) ∘L transitionLE R hhk

private theorem eval_stageMulAddChar {t : R} (ht : ‖t‖ < 1) {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) (c : AnalyticStage p h R) (x : ℤ_[p]) :
    AnalyticStage.eval R (stageMulAddChar hhk hk c) x =
      PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) x *
        AnalyticStage.eval R c x := by
  rw [stageMulAddChar, ContinuousLinearMap.comp_apply, eval_smulLeft, eval_transitionLE,
    eval_addCharExpansion ℤ_[p] hk (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht), smul_eq_mul]

/-- **Multiplication by the character `χ_t(x) = (1 + t) ^ x`** on the locally analytic functions
`LA(ℤ_p, R)`, for `‖t‖ < 1`. A vector of level `h` is re-expanded to a level at which `χ_t` is
analytic and multiplied there by the expansion of `χ_t`. -/
noncomputable def mulAddChar (t : R) (ht : ‖t‖ < 1) :
    LocallyAnalytic p R R →ₗ[R] LocallyAnalytic p R R :=
  Module.DirectLimit.lift R ℕ _ _
    (fun h ↦ ofStage R (max h (addCharLevel (p := p) ht)) ∘ₗ
      (stageMulAddChar (le_max_left h _) (lt_amiceRadius_max ht h)).toLinearMap)
    fun h k hhk c ↦ eval_injective R (PadicInt.isSMulRegular_natCast_p_of_module ℚ_[p]) <|
      ContinuousMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, eval_ofStage,
          eval_stageMulAddChar ht, eval_transitionLE]

private theorem mulAddChar_ofStage_max (t : R) (ht : ‖t‖ < 1) (h : ℕ) (c : AnalyticStage p h R) :
    mulAddChar t ht (ofStage R h c) = ofStage R (max h (addCharLevel (p := p) ht))
      (stageMulAddChar (le_max_left h _) (lt_amiceRadius_max ht h) c) :=
  lift_ofStage R _ _ h c

/-- **Multiplication by `χ_t` evaluates to the pointwise product** `x ↦ χ_t(x) f(x)`. -/
@[simp]
theorem eval_mulAddChar {t : R} (ht : ‖t‖ < 1) (f : LocallyAnalytic p R R) (x : ℤ_[p]) :
    eval R (mulAddChar t ht f) x =
      PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) x *
        eval R f x := by
  obtain ⟨h, c, rfl⟩ := exists_ofStage R f
  rw [mulAddChar_ofStage_max, eval_ofStage, eval_ofStage, eval_stageMulAddChar ht]

/-- **Multiplication by `χ_t` is computed on every stage where `χ_t` is analytic:** for a vector
`c` of level `h` and a level `k ≥ h` with `‖t‖ < r_k`, `χ_t c` is the class of the expansion of
`χ_t` at level `k` times the re-expansion of `c` to level `k`. -/
theorem mulAddChar_ofStage {t : R} (ht : ‖t‖ < 1) {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) (c : AnalyticStage p h R) :
    mulAddChar t ht (ofStage R h c) =
      ofStage R k (smulLeft R (addCharExpansion p k t hk) (transitionLE R hhk c)) :=
  eval_injective R (PadicInt.isSMulRegular_natCast_p_of_module ℚ_[p]) <|
    ContinuousMap.ext fun x ↦ by
      rw [eval_mulAddChar ht, eval_ofStage, eval_ofStage, eval_smulLeft, eval_transitionLE,
        eval_addCharExpansion ℤ_[p] hk (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht), smul_eq_mul]

/-- Multiplication by the trivial character `χ_0 = 1` is the identity. -/
@[simp]
theorem mulAddChar_zero (f : LocallyAnalytic p R R) :
    mulAddChar (0 : R) (by simp) f = f := by
  refine eval_injective R (PadicInt.isSMulRegular_natCast_p_of_module ℚ_[p]) <|
    ContinuousMap.ext fun x ↦ ?_
  rw [eval_mulAddChar, ← PadicInt.eq_addChar_of_value_at_one _ (κ := 1) continuous_const
    (by simp)]
  simp

/-- **Twisting twice is twisting by the product character:**
`χ_t (χ_w f) = χ_{(1 + t)(1 + w) - 1} f`. -/
theorem mulAddChar_mulAddChar {t w : R} (ht : ‖t‖ < 1) (hw : ‖w‖ < 1)
    (f : LocallyAnalytic p R R) :
    mulAddChar t ht (mulAddChar w hw f) = mulAddChar ((1 + t) * (1 + w) - 1)
      (norm_mul_sub_one_lt le_rfl (by simpa using ht) (by simpa using hw)) f := by
  refine eval_injective R (PadicInt.isSMulRegular_natCast_p_of_module ℚ_[p]) <|
    ContinuousMap.ext fun x ↦ ?_
  rw [eval_mulAddChar, eval_mulAddChar, eval_mulAddChar, ← mul_assoc, ← mul_apply,
    PadicInt.addChar_of_value_at_one_mul_addChar_of_value_at_one]

end LocallyAnalytic

/-! ### Twisting distributions by a character -/

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [Module ℚ_[p] K] [IsBoundedSMul ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- **The twist of a locally analytic distribution by the character** `χ_t(x) = (1 + t) ^ x`,
for `‖t‖ < 1`: `(χ_t μ)(f) = μ(χ_t f)`. -/
noncomputable def mulAddChar (t : K) (ht : ‖t‖ < 1) :
    LocallyAnalyticDistribution p K →ₗ[K] LocallyAnalyticDistribution p K :=
  dualMap (LocallyAnalytic.mulAddChar t ht) (k := fun h ↦ max h (addCharLevel (p := p) ht))
    (fun h ↦ smulLeft K (addCharExpansion p _ t (lt_amiceRadius_max ht h)) ∘L
      transitionLE K (le_max_left h _))
    fun _ c ↦ LocallyAnalytic.mulAddChar_ofStage ht _ _ c

/-- The distribution `χ_t μ` takes the value `μ(χ_t f)` on `f`. -/
@[simp]
theorem coe_mulAddChar_apply {t : K} (ht : ‖t‖ < 1) (μ : LocallyAnalyticDistribution p K)
    (f : LocallyAnalytic p K K) :
    (mulAddChar t ht μ : Module.Dual K (LocallyAnalytic p K K)) f =
      (μ : Module.Dual K (LocallyAnalytic p K K)) (LocallyAnalytic.mulAddChar t ht f) :=
  coe_dualMap_apply μ f

/-- The restriction of `χ_t μ` to the stage of level `h` is the restriction of `μ` to any level
`k ≥ h` with `‖t‖ < r_k`, composed with re-expansion to level `k` and multiplication by the
expansion of `χ_t`. -/
theorem stage_mulAddChar {t : K} (ht : ‖t‖ < 1) {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) (μ : LocallyAnalyticDistribution p K) :
    stage h (mulAddChar t ht μ) =
      stage k μ ∘L smulLeft K (addCharExpansion p k t hk) ∘L transitionLE K hhk := by
  ext c
  simp [stage_apply, LocallyAnalytic.mulAddChar_ofStage ht hhk hk]

/-- The twist by `χ_t` bounds the stage seminorm of level `h` by the stage seminorm of any level
`k ≥ h` with `‖t‖ < r_k`. -/
theorem stageSeminorm_mulAddChar_le {t : K} (ht : ‖t‖ < 1) {h k : ℕ} (hhk : h ≤ k)
    (hk : ‖t‖ < amiceRadius p k) (μ : LocallyAnalyticDistribution p K) :
    stageSeminorm h (mulAddChar t ht μ) ≤ stageSeminorm k μ := by
  rw [stageSeminorm_apply, stageSeminorm_apply, stage_mulAddChar ht hhk hk]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    mul_le_of_le_one_right (norm_nonneg _) <| (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul ((opNorm_smulLeft_le _).trans (norm_addCharExpansion_le hk))
    (opNorm_transitionLE_le_one hhk) (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- The twist by the trivial character `χ_0 = 1` is the identity. -/
@[simp]
theorem mulAddChar_zero (μ : LocallyAnalyticDistribution p K) :
    mulAddChar (0 : K) (by simp) μ = μ :=
  Subtype.ext <| LinearMap.ext fun f ↦ by simp

/-- **Twisting twice is twisting by the product character:**
`χ_t (χ_w μ) = χ_{(1 + t)(1 + w) - 1} μ`. -/
theorem mulAddChar_mulAddChar {t w : K} (ht : ‖t‖ < 1) (hw : ‖w‖ < 1)
    (μ : LocallyAnalyticDistribution p K) :
    mulAddChar t ht (mulAddChar w hw μ) = mulAddChar ((1 + t) * (1 + w) - 1)
      (norm_mul_sub_one_lt le_rfl (by simpa using ht) (by simpa using hw)) μ := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  simp only [coe_mulAddChar_apply, LocallyAnalytic.mulAddChar_mulAddChar, mul_comm (1 + w)]

/-- On the distribution of a measure, the twist by `χ_t` is the measure weighted by `χ_t`. -/
@[simp]
theorem mulAddChar_ofMeasure {t : K} (ht : ‖t‖ < 1) (μ : AbstractMeasure ℤ_[p] K K) :
    mulAddChar t ht (ofMeasure μ) = ofMeasure (AbstractMeasure.weight
      ⟨PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht),
        PadicInt.continuous_addChar_of_value_at_one _⟩ μ) := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  rw [coe_mulAddChar_apply, coe_ofMeasure_apply, coe_ofMeasure_apply, AbstractMeasure.weight_apply]
  congr 1
  ext x
  simp [eval_mulAddChar ht]

/-- The twist by `χ_t` multiplies the point mass `δ_x` by `χ_t(x)`. -/
@[simp]
theorem mulAddChar_dirac {t : K} (ht : ‖t‖ < 1) (x : ℤ_[p]) :
    mulAddChar t ht (dirac x) =
      PadicInt.addChar_of_value_at_one t (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) x •
        dirac (K := K) x :=
  Subtype.ext <| LinearMap.ext fun f ↦ by simp

end LocallyAnalyticDistribution

end TauCeti
