/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Scalar matrices on finite `Lᵖ` spaces of the complex interpolation space

Let `(X₀, X₁)` be a compatible couple of complex normed spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, and write `[X₀, X₁]_θ` for the complex interpolation space
`TauCeti.CompatibleCouple.ComplexMethodSpace θ`. Let `ρ` and `σ` be finite measures on finite
discrete spaces `ι` and `κ`, and let `k : κ → ι → ℂ` be a scalar matrix, acting on functions by
`x ↦ (∑ i, k j i • x i)ⱼ`. If this matrix is bounded from `L^{p₀}(ρ; X₀)` to `L^{p₀}(σ; X₀)` with
constant `C₀` and from `L^{p₁}(ρ; X₁)` to `L^{p₁}(σ; X₁)` with constant `C₁`, then it is bounded
from `Lᵖ(ρ; [X₀, X₁]_θ)` to `Lᵖ(σ; [X₀, X₁]_θ)` with constant `C₀ ^ (1 - θ) C₁ ^ θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le`). This is the counterpart for
the complex method of `TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le`, and it is how
martingale type and cotype pass to complex interpolation spaces.

## The argument

Since the endpoint exponents differ, the endpoint operators are not the restrictions of one map of
couples. Transported to finite `ℓ^{p_m}` sums along the isometries `x ↦ (ρ{i} ^ (1 / p_m) x i)ᵢ`,
the matrix becomes `σ{j} ^ (1 / p_m) k j i ρ{i} ^ (-1 / p_m)`, which depends on the endpoint `m`.
The entries

`φ j i z = k j i (σ{j} / ρ{i}) ^ ((1 - z) / p₀ + z / p₁)`,

set to zero when one of the two atoms is null, are entire in `z` and bounded on the strip
`0 ≤ re z ≤ 1`. On the line `re z = m` they differ from the transported endpoint matrix by factors
of modulus one, one for each row and one for each column, so the analytic family of matrices
`z ↦ (φ j i z)` is bounded by `C₀` on `ℓ^{p₀}(X₀)` on the line `re z = 0` and by `C₁` on
`ℓ^{p₁}(X₁)` on the line `re z = 1`. Stein's interpolation theorem
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_analyticFamilyMap_le`) on the couples of finite
`ℓᵖ` sums, together with their isometric identification
`[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ = ℓᵖ([X₀, X₁]_θ)`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpEquiv`), bounds the matrix `(φ j i θ)` on
`ℓᵖ([X₀, X₁]_θ)` by `C₀ ^ (1 - θ) C₁ ^ θ`. At `z = θ` it is the matrix `k` transported along the
`Lᵖ` weights `ρ{i} ^ (1 / p)` and `σ{j} ^ (1 / p)`. The entries from a null atom of `ρ` to an atom
of positive mass of `σ`, which this transport drops, act as zero on `[X₀, X₁]_θ`: either they
vanish, or the endpoint bounds force `X₀` and `X₁`, and hence `[X₀, X₁]_θ`, to be trivial.

## References

* E. M. Stein, *Interpolation of linear operators*, Trans. Amer. Math. Soc. 83 (1956), 482–492.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Chapter 4 and §5.1.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines MeasureTheory Set TauCeti.Complex.HadamardThreeLines
open scoped ENNReal NNReal

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V ι κ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} [Fintype ι] [Fintype κ]
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}

/-- The sum of the coordinate maps `x ↦ c (j, i) • single j (x i)` is the action of the matrix
`c` on finite families. -/
private theorem sum_smul_single_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ≥0∞} [DecidableEq κ] (c : κ × ι → ℂ) (x : PiLp r fun _ : ι => E) :
    ∑ ji : κ × ι, c ji • PiLp.single r (β := fun _ : κ => E) ji.1 (x ji.2) =
      WithLp.toLp r fun j => ∑ i, c (j, i) • x i := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp

namespace ComplexMethodSpace

/-- **Stein interpolation of analytic matrix families on finite `ℓᵖ` sums.** Let `φ j i` be entire
functions bounded on the closed strip `0 ≤ re z ≤ 1`. If the matrices `(φ j i z)` act on
`ℓ^{p₀}(X₀)` with norm at most `M₀` on the line `re z = 0` and on `ℓ^{p₁}(X₁)` with norm at most
`M₁` on the line `re z = 1`, then `(φ j i θ)` acts on `ℓᵖ([X₀, X₁]_θ)` with norm at most
`M₀ ^ (1 - θ) M₁ ^ θ`. -/
private theorem norm_toLp_sum_smul_le_of_differentiable [Fact (1 ≤ p)] (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {φ : κ → ι → ℂ → ℂ} (hφ : ∀ j i, Differentiable ℂ (φ j i))
    (hb : ∀ j i, ∃ M, ∀ z ∈ verticalClosedStrip 0 1, ‖φ j i z‖ ≤ M) {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ (t : ℝ) (x : PiLp p₀ fun _ : ι => X₀),
      ‖WithLp.toLp p₀ fun j => ∑ i, φ j i (t * I) • x i‖ ≤ M₀ * ‖x‖)
    (h₁ : ∀ (t : ℝ) (x : PiLp p₁ fun _ : ι => X₁),
      ‖WithLp.toLp p₁ fun j => ∑ i, φ j i (1 + t * I) • x i‖ ≤ M₁ * ‖x‖)
    (y : PiLp p fun _ : ι => C.ComplexMethodSpace θ) :
    ‖WithLp.toLp p fun j => ∑ i, φ j i θ • y i‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖y‖ := by
  classical
  have hT := IsBoundedAnalyticFamily.sum_smul (C := C.piLp ι p₀ p₁) (D := C.piLp κ p₀ p₁)
    Finset.univ (φ := fun ji : κ × ι => φ ji.1 ji.2) (fun ji => hφ ji.1 ji.2)
    (fun ji => hb ji.1 ji.2)
    (fun ji => (C.sumSingle p₀ p₁ ji.1).comp (C.sumProj p₀ p₁ ji.2))
    (fun ji => (PiLp.singleCLM p₀ ℂ (fun _ : κ => X₀) ji.1).comp
      (PiLp.proj p₀ (fun _ : ι => X₀) ji.2))
    (fun ji => (PiLp.singleCLM p₁ ℂ (fun _ : κ => X₁) ji.1).comp
      (PiLp.proj p₁ (fun _ : ι => X₁) ji.2))
    (fun ji x => by simp) (fun ji x => by simp)
  set v := piLpEquiv hθ hp y with hv_def
  have hy (i : ι) : C.sumProj p₀ p₁ i (toSum v) = toSum (y i) := by
    rw [← toSum_piLpProj, hv_def, piLpEquiv_apply, piLpProj_ofPiLp]
  have hv (j : κ) : piLpProj p₀ p₁ j (analyticFamilyMap θ hT v) = ∑ i, φ j i θ • y i := by
    refine ext ?_
    simp [toSum_piLpProj, toSum_analyticFamilyMap, map_sum, map_smul, hy,
      Fintype.sum_prod_type, Pi.single_apply]
  have hbd := norm_analyticFamilyMap_le hT (Ioo_subset_Icc_self hθ) hM₀ hM₁
    (fun t x => by simpa [sum_smul_single_proj] using h₀ t x)
    (fun t x => by simpa [sum_smul_single_proj] using h₁ t x) v
  calc ‖WithLp.toLp p fun j => ∑ i, φ j i θ • y i‖
      = ‖(piLpEquiv hθ hp).symm (analyticFamilyMap θ hT v)‖ := by
        rw [piLpEquiv_symm_apply]
        simp only [hv]
    _ = ‖analyticFamilyMap θ hT v‖ := LinearIsometryEquiv.norm_map _ _
    _ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖v‖ := hbd
    _ = M₀ ^ (1 - θ) * M₁ ^ θ * ‖y‖ := by rw [hv_def, LinearIsometryEquiv.norm_map]

end ComplexMethodSpace

/-! ### Weighted finite `Lᵖ` spaces -/

section Weighted

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] {ρ : Measure ι} {σ : Measure κ}

/-- The entries `k j i (σ {j} / ρ {i}) ^ c` of the matrix `k` conjugated by the diagonal weights
`σ {j} ^ c` and `ρ {i} ^ (-c)`, written with the complex exponential so that they are entire in
`c`, and set to zero when one of the two atoms is null. -/
private def weightedEntry (ρ : Measure ι) (σ : Measure κ) (k : κ → ι → ℂ) (c : ℂ) (j : κ)
    (i : ι) : ℂ :=
  if σ {j} = 0 ∨ ρ {i} = 0 then 0
  else k j i * exp (c * (Real.log (σ.real {j}) - Real.log (ρ.real {i})))

omit [Fintype ι] [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
private theorem differentiable_weightedEntry (k : κ → ι → ℂ) (j : κ) (i : ι) :
    Differentiable ℂ fun c => weightedEntry ρ σ k c j i := by
  unfold weightedEntry
  split_ifs <;> fun_prop

omit [Fintype ι] [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
/-- The conjugated entries are bounded for exponents with bounded real part. -/
private theorem norm_weightedEntry_le (k : κ → ι → ℂ) (j : κ) (i : ι) {c : ℂ} {b : ℝ}
    (hc : |c.re| ≤ b) :
    ‖weightedEntry ρ σ k c j i‖ ≤
      ‖k j i‖ * Real.exp (b * |Real.log (σ.real {j}) - Real.log (ρ.real {i})|) := by
  unfold weightedEntry
  split_ifs
  · rw [norm_zero]
    positivity
  · rw [norm_mul, ← ofReal_sub, norm_exp, re_mul_ofReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr))

omit [Fintype ι] [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
/-- At a real exponent `a`, the conjugated entry times `ρ {i} ^ a` is `σ {j} ^ a` times the
entry of `k`. -/
private theorem weightedEntry_mul_rpow [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (k : κ → ι → ℂ)
    {j : κ} {i : ι} (hj : σ {j} ≠ 0) (hi : ρ {i} ≠ 0) (a : ℝ) :
    weightedEntry ρ σ k a j i * ((ρ.real {i} ^ a : ℝ) : ℂ) =
      ((σ.real {j} ^ a : ℝ) : ℂ) * k j i := by
  simp only [weightedEntry, hj, hi, or_self, ↓reduceIte]
  rw [Real.rpow_def_of_pos (measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).2 hi)),
    Real.rpow_def_of_pos (measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).2 hj)),
    ofReal_exp, ofReal_exp, mul_assoc, ← exp_add, mul_comm]
  congr 2
  push_cast
  ring

/-- `‖exp (c log m)‖ = m ^ re c` for `m > 0`. -/
private theorem norm_exp_mul_log {c : ℂ} {m : ℝ} (hm : 0 < m) :
    ‖exp (c * Real.log m)‖ = m ^ c.re := by
  rw [norm_exp, re_mul_ofReal, Real.rpow_def_of_pos hm, mul_comm]

omit [Fintype ι] [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
private theorem weight_nonneg (ρ : Measure ι) (r : ℝ≥0∞) (i : ι) :
    0 ≤ if ρ {i} = 0 then 0 else ρ.real {i} ^ r.toReal⁻¹ := by
  split_ifs <;> positivity

/-- **The boundary estimate.** If the matrix `k` maps `Lʳ(ρ; E)` to `Lʳ(σ; E)` with norm at most
`M`, then for `re c = 1 / r` the conjugated matrix `weightedEntry ρ σ k c` maps `ℓʳ(E)` to `ℓʳ(E)`
with norm at most `M`: up to factors of modulus one, it is `k` transported along the isometries
`x ↦ (ρ {i} ^ (1 / r) x i)ᵢ`. -/
private theorem norm_toLp_sum_weightedEntry_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [IsFiniteMeasure ρ] [IsFiniteMeasure σ] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (k : κ → ι → ℂ) {M : ℝ≥0}
    (h : ∀ x : ι → E, eLpNorm (fun j ↦ ∑ i, k j i • x i) r σ ≤ M * eLpNorm x r ρ)
    {c : ℂ} (hc : c.re = r.toReal⁻¹) (x : PiLp r fun _ : ι => E) :
    ‖WithLp.toLp r fun j => ∑ i, weightedEntry ρ σ k c j i • x i‖ ≤ M * ‖x‖ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set y : ι → E := fun i => if ρ {i} = 0 then 0 else exp (-(c * Real.log (ρ.real {i}))) • x i
  -- Up to a factor `exp (c log σ {j})` of modulus `σ {j} ^ (1 / r)`, the rows are those of `k y`.
  have hcoord (j : κ) : ∑ i, weightedEntry ρ σ k c j i • x i =
      if σ {j} = 0 then 0 else exp (c * Real.log (σ.real {j})) • ∑ i, k j i • y i := by
    split_ifs with hj
    · simp [weightedEntry, hj]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ρ {i} = 0
    · simp [weightedEntry, hi, y]
    simp only [weightedEntry, hj, hi, or_self, ↓reduceIte, y, smul_smul]
    rw [mul_sub, sub_eq_add_neg, exp_add]
    congr 1
    ring
  have hL : ‖WithLp.toLp r fun j => ∑ i, weightedEntry ρ σ k c j i • x i‖ₑ =
      eLpNorm (fun j ↦ ∑ i, k j i • y i) r σ := by
    rw [← eLpNorm_count_eq_enorm_toLp, eLpNorm_eq_eLpNorm_count_mul_norm (μ := σ) hr0]
    refine eLpNorm_congr_norm_ae .of_discrete .of_discrete (.of_forall fun j => ?_)
    rw [hcoord, Real.norm_of_nonneg (mul_nonneg (weight_nonneg σ r j) (norm_nonneg _))]
    split_ifs with hj
    · simp
    rw [norm_smul, norm_exp_mul_log (measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).2 hj)),
      hc]
  -- The values `y i` have `Lʳ(ρ)` seminorm at most `‖x‖`.
  have hR : eLpNorm y r ρ ≤ ‖x‖ₑ := by
    rw [eLpNorm_eq_eLpNorm_count_mul_norm (μ := ρ) hr0, ← WithLp.toLp_ofLp r x,
      ← eLpNorm_count_eq_enorm_toLp]
    refine eLpNorm_mono .of_discrete fun i => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg ρ r i) (norm_nonneg _))]
    by_cases hi : ρ {i} = 0
    · simp [hi]
    have hm : 0 < ρ.real {i} := measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).2 hi)
    simp only [y, hi, ↓reduceIte, norm_smul, ← neg_mul, norm_exp_mul_log hm, neg_re, hc]
    rw [Real.rpow_neg hm.le, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have key : _ ≤ (M : ℝ≥0∞) * ‖x‖ₑ := hL.trans_le ((h y).trans (by gcongr))
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

omit [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
/-- If the matrix `k` maps `Lʳ(ρ; E)` to `Lʳ(σ; E)` boundedly and has a nonzero entry from a null
atom of `ρ` to an atom of positive mass of `σ`, then `E` is trivial. -/
private theorem eq_zero_of_measure_eq_zero [Countable κ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (k : κ → ι → ℂ) {M : ℝ≥0}
    (h : ∀ x : ι → E, eLpNorm (fun j ↦ ∑ i, k j i • x i) r σ ≤ M * eLpNorm x r ρ)
    {j : κ} {i : ι} (hj : σ {j} ≠ 0) (hi : ρ {i} = 0) (hk : k j i ≠ 0) (x : E) : x = 0 := by
  classical
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hs : eLpNorm (Pi.single i x) r ρ = 0 := by
    refine (eLpNorm_eq_zero_iff hr0).2 (ae_iff_of_countable.2 fun i' hi' => ?_)
    rw [Pi.single_apply, ite_eq_right_iff.2 fun h => by subst h; exact (hi' hi).elim,
      Pi.zero_apply]
  have hz := h (Pi.single i x)
  rw [hs, mul_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff hr0] at hz
  have hzj := ae_iff_of_countable.1 hz j hj
  simp only [Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Pi.zero_apply] at hzj
  exact (smul_eq_zero.1 hzj).resolve_left hk

omit [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
/-- If the matrix `k` is bounded from `L^{p₀}(ρ; X₀)` to `L^{p₀}(σ; X₀)` and from
`L^{p₁}(ρ; X₁)` to `L^{p₁}(σ; X₁)`, its entries from null atoms of `ρ` to atoms of positive mass
of `σ` annihilate `[X₀, X₁]_θ`: either they vanish, or `X₀` and `X₁` are trivial. -/
private theorem smul_eq_zero_of_measure_eq_zero [Countable κ] (k : κ → ι → ℂ) {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₀ σ ≤ C₀ * eLpNorm x p₀ ρ)
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₁ σ ≤ C₁ * eLpNorm x p₁ ρ)
    {j : κ} {i : ι} (hj : σ {j} ≠ 0) (hi : ρ {i} = 0) (u : C.ComplexMethodSpace θ) :
    k j i • u = 0 := by
  by_cases hk : k j i = 0
  · simp [hk]
  obtain ⟨x₀, x₁, hx⟩ := C.exists_fstToSum_add_sndToSum_eq (ComplexMethodSpace.toSum u)
  have hu : u = 0 := ComplexMethodSpace.ext <| by
    rw [← hx, eq_zero_of_measure_eq_zero k h₀ hj hi hk x₀,
      eq_zero_of_measure_eq_zero k h₁ hj hi hk x₁]
    simp
  simp [hu]

omit [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
/-- At the interpolated exponent, the conjugated matrix applied to the weighted values
`ρ {i} ^ (1 / p) y i` has rows `σ {j} ^ (1 / p) ∑ i, k j i • y i`. -/
private theorem norm_sum_weightedEntry_smul_eq [Countable κ] [IsFiniteMeasure ρ]
    [IsFiniteMeasure σ] (k : κ → ι → ℂ) {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₀ σ ≤ C₀ * eLpNorm x p₀ ρ)
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₁ σ ≤ C₁ * eLpNorm x p₁ ρ)
    (r : ℝ≥0∞) (y : ι → C.ComplexMethodSpace θ) (j : κ) :
    ‖∑ i, weightedEntry ρ σ k (r.toReal⁻¹ : ℝ) j i •
        (((if ρ {i} = 0 then 0 else ρ.real {i} ^ r.toReal⁻¹ : ℝ) : ℂ) • y i)‖ =
      ‖(if σ {j} = 0 then 0 else σ.real {j} ^ r.toReal⁻¹) * ‖∑ i, k j i • y i‖‖ := by
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg σ r j) (norm_nonneg _))]
  by_cases hj : σ {j} = 0
  · simp [weightedEntry, hj]
  have hsum : ∑ i, weightedEntry ρ σ k (r.toReal⁻¹ : ℝ) j i •
      (((if ρ {i} = 0 then 0 else ρ.real {i} ^ r.toReal⁻¹ : ℝ) : ℂ) • y i) =
        ((σ.real {j} ^ r.toReal⁻¹ : ℝ) : ℂ) • ∑ i, k j i • y i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ρ {i} = 0
    · rw [smul_eq_zero_of_measure_eq_zero k h₀ h₁ hj hi (y i), smul_zero]
      simp [weightedEntry, hi]
    simp only [hi, ↓reduceIte, smul_smul, weightedEntry_mul_rpow k hj hi]
  rw [hsum, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [hj, ↓reduceIte]

namespace ComplexMethodSpace

omit [Fintype κ] in
/-- **Scalar matrices on `Lᵖ` of the complex interpolation space.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, and let `ρ` and `σ` be finite measures on
finite discrete spaces `ι` and `κ`. If the scalar matrix `k`, acting by
`x ↦ (∑ i, k j i • x i)ⱼ`, maps `L^{p₀}(ρ; X₀)` to `L^{p₀}(σ; X₀)` with constant `C₀` and
`L^{p₁}(ρ; X₁)` to `L^{p₁}(σ; X₁)` with constant `C₁`, then it maps `Lᵖ(ρ; [X₀, X₁]_θ)` to
`Lᵖ(σ; [X₀, X₁]_θ)` with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem eLpNorm_sum_smul_le [Finite κ] [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (k : κ → ι → ℂ)
    {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₀ σ ≤ C₀ * eLpNorm x p₀ ρ)
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₁ σ ≤ C₁ * eLpNorm x p₁ ρ)
    (y : ι → C.ComplexMethodSpace θ) :
    eLpNorm (fun j ↦ ∑ i, k j i • y i) p σ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm y p ρ := by
  have := Fintype.ofFinite κ
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have ha₀ : 0 ≤ p₀.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have ha₁ : 0 ≤ p₁.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  -- The analytic family of conjugated matrices, with exponent `A z = (1 - z) / p₀ + z / p₁`.
  set A : ℂ → ℂ := fun z => (1 - z) * p₀.toReal⁻¹ + z * p₁.toReal⁻¹
  have hA (z : ℂ) : (A z).re = (1 - z.re) * p₀.toReal⁻¹ + z.re * p₁.toReal⁻¹ := by simp [A]
  have hAθ : A θ = ((p.toReal⁻¹ : ℝ) : ℂ) := by
    simp only [A, inv_toReal_eq_of_inv_eq (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne'
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁)).ne' (Ioo_subset_Icc_self hθ) hp]
    push_cast
    ring
  have hb (j : κ) (i : ι) : ∃ M, ∀ z ∈ verticalClosedStrip 0 1,
      ‖weightedEntry ρ σ k (A z) j i‖ ≤ M := by
    refine ⟨_, fun z hz => norm_weightedEntry_le k j i (b := p₀.toReal⁻¹ + p₁.toReal⁻¹) ?_⟩
    rw [mem_verticalClosedStrip_iff] at hz
    rw [hA]
    exact abs_le.2 ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  -- Stein's theorem for the family, applied to the weighted values `ρ {i} ^ (1 / p) y i`.
  set y' : PiLp p fun _ : ι => C.ComplexMethodSpace θ := WithLp.toLp p fun i =>
    (((if ρ {i} = 0 then 0 else ρ.real {i} ^ p.toReal⁻¹ : ℝ) : ℂ) • y i)
  have hφ (j : κ) (i : ι) : Differentiable ℂ fun z => weightedEntry ρ σ k (A z) j i :=
    (differentiable_weightedEntry k j i).comp (by fun_prop)
  have key := norm_toLp_sum_smul_le_of_differentiable hθ hp hφ hb C₀.coe_nonneg
    C₁.coe_nonneg (fun t x => norm_toLp_sum_weightedEntry_smul_le k h₀ (by rw [hA]; simp) x)
    (fun t x => norm_toLp_sum_weightedEntry_smul_le k h₁ (by rw [hA]; simp) x) y'
  simp only [hAθ] at key
  -- Both sides are the weighted `ℓᵖ` forms of the `Lᵖ` seminorms.
  have hL : ‖WithLp.toLp p fun j => ∑ i, weightedEntry ρ σ k (p.toReal⁻¹ : ℝ) j i • y' i‖ₑ =
      eLpNorm (fun j ↦ ∑ i, k j i • y i) p σ := by
    rw [← eLpNorm_count_eq_enorm_toLp, eLpNorm_eq_eLpNorm_count_mul_norm (μ := σ) hp0]
    exact eLpNorm_congr_norm_ae .of_discrete .of_discrete
      (.of_forall (norm_sum_weightedEntry_smul_eq k h₀ h₁ p y))
  have hR : ‖y'‖ₑ = eLpNorm y p ρ := by
    rw [eLpNorm_eq_eLpNorm_count_mul_norm (μ := ρ) hp0, ← WithLp.toLp_ofLp p y',
      ← eLpNorm_count_eq_enorm_toLp]
    refine eLpNorm_congr_norm_ae .of_discrete .of_discrete (.of_forall fun i => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg ρ p i) (norm_nonneg _)), WithLp.ofLp_toLp,
      norm_smul, norm_real, Real.norm_of_nonneg (weight_nonneg ρ p i)]
  rw [← hL, ← hR, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal (p := C₁),
    ENNReal.ofReal_rpow_of_nonneg C₀.coe_nonneg (sub_nonneg.2 hθ.2.le),
    ENNReal.ofReal_rpow_of_nonneg C₁.coe_nonneg hθ.1.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

end ComplexMethodSpace

end Weighted

end TauCeti.CompatibleCouple
