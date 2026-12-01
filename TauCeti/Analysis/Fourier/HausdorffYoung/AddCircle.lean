/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# The Hausdorff–Young inequality for Fourier series

On the circle `AddCircle T` with its normalized Haar measure, the Fourier coefficients
`f̂ n = ∫ e_{-n} f` and the Fourier series `∑ c n e_n` exchange `Lᵖ` and `ℓ^{p'}`, for `1 ≤ p ≤ 2`
and the conjugate exponent `p'` (`1 / p + 1 / p' = 1`). Sequences on `ℤ` are measured by the
`Lᵖ` seminorms of the counting measure, which are the `ℓᵖ` norms
(`MeasureTheory.eLpNorm_count_eq_tsum`).

* **Hausdorff's inequality** `‖f̂‖_{ℓ^{p'}(ℤ)} ≤ ‖f‖_{Lᵖ}` (`TauCeti.eLpNorm_fourierCoeff_le`).
  No hypothesis on `f` is needed: a function that is not integrable has all Fourier coefficients
  `0`. In particular the Fourier coefficients of `f ∈ Lᵖ` lie in `ℓ^{p'}`
  (`MeasureTheory.MemLp.memℓp_fourierCoeff`).
* **Young's inequality** `‖∑ c n e_n‖_{L^{p'}} ≤ ‖c‖_{ℓᵖ(ℤ)}`: for trigonometric polynomials
  (`TauCeti.eLpNorm_sum_fourier_smul_le`), and, for every `c ∈ ℓᵖ(ℤ)`, the sum in `L²` of the
  Fourier series is a function with Fourier coefficients `c` and `L^{p'}` norm at most `‖c‖_{ℓᵖ}`
  (`Memℓp.exists_memLp_and_fourierCoeff_eq_and_eLpNorm_le`).

At `p = 2` both are Parseval's identity, which in this normalization reads
`‖f̂‖_{ℓ²(ℤ)} = ‖f‖_{L²}` (`MeasureTheory.MemLp.eLpNorm_fourierCoeff_two_eq`); at `p = 1` they are
the trivial bounds `‖f̂‖_{ℓ^∞} ≤ ‖f‖_{L¹}` (`TauCeti.eLpNorm_fourierCoeff_top_le`) and
`‖∑ c n e_n‖_{L^∞} ≤ ‖c‖_{ℓ¹}` (`TauCeti.eLpNorm_sum_fourier_smul_top_le`), since `|e_n| = 1`.

## The argument

Both inequalities interpolate these endpoints by the Riesz–Thorin theorem between the bounds
`L¹ → L^∞` and `L² → L²` (`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le`), which is
stated for linear maps on simple functions. For Hausdorff's inequality the map sends a simple
function on the circle to its Fourier coefficients; the Haar measure is finite, so simple functions
are integrable and the coefficients are linear on them. A function `f ∈ Lᵖ` is the limit of simple
functions `gₙ` both in `L¹` and in `Lᵖ`; the `L¹` convergence makes `ĝₙ → f̂` at every frequency,
by the `ℓ^∞` bound, and Fatou's lemma for the `ℓ^{p'}` norms passes the inequality to the limit
(`MeasureTheory.Integrable.eLpNorm_le_of_forall_simpleFunc`). This is the argument for the
Fourier integral on a Euclidean space (`MeasureTheory.Integrable.eLpNorm_fourier_le`), with the
counting measure on the frequency side.

For Young's inequality the map sends a simple sequence `c` to the trigonometric polynomial
`∑_{n ∈ s} c n e_n` over a fixed finite set `s`; its Fourier coefficients are those of `c` on `s`
(`TauCeti.fourierCoeff_sum_fourier_smul`), so Parseval's identity gives the `L²` bound. A
sequence `c ∈ ℓᵖ(ℤ)` lies in `ℓ²(ℤ)`, so it is the coefficient sequence of an `L²` function `F`,
whose Fourier series converges to `F` in `L²`. Along a sequence of partial sums the convergence
holds almost everywhere, and Fatou's lemma passes the inequality for the partial sums to `F`.

## References

* F. Hausdorff, *Eine Ausdehnung des Parsevalschen Satzes über Fourierreihen*, Math. Z. 16
  (1923).
* W. H. Young, *On the determination of the summability of a function by means of its Fourier
  constants*, Proc. London Math. Soc. 12 (1913).
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Chapter IV, §2.
* A. Zygmund, *Trigonometric Series*, Chapter XII, §2.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 1.3.4 (Riesz–Thorin).
-/

public section

open MeasureTheory Filter Topology Set AddCircle
open scoped ENNReal NNReal

variable {T : ℝ} [Fact (0 < T)]

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The `ℓ^∞` bound for Fourier coefficients**: `‖f̂‖_{ℓ^∞} ≤ ‖f‖_{L¹}` on the circle. -/
theorem eLpNorm_fourierCoeff_top_le (f : AddCircle T → E) :
    eLpNorm (fourierCoeff f) ∞ Measure.count ≤ eLpNorm f 1 haarAddCircle := by
  rw [eLpNorm_count_top]
  exact iSup_le (eNorm_fourierCoeff_le_eLpNorm_one f)

end Normed

end TauCeti

namespace TauCeti.HausdorffYoung

/-- The Fourier coefficients of simple functions on the circle, as a linear map into
almost-everywhere classes of sequences for the counting measure. It is the operator to which
Riesz–Thorin is applied. -/
private noncomputable def fourierCoeffSimpleFunc :
    SimpleFunc (AddCircle T) ℂ →ₗ[ℂ] (ℤ →ₘ[Measure.count] ℂ) where
  toFun g := AEEqFun.mk (fourierCoeff g) .of_discrete
  map_add' g h := by
    rw [AEEqFun.mk_add_mk, FunLike.coe_add,
      fourierCoeff.add (SimpleFunc.integrable_of_isFiniteMeasure g)
        (SimpleFunc.integrable_of_isFiniteMeasure h)]
  map_smul' c g := by
    rw [AEEqFun.smul_mk, FunLike.coe_smul]
    congr 1
    exact funext (fourierCoeff.const_smul g c)

/-- The norms of `fourierCoeffSimpleFunc` are those of the Fourier coefficients. -/
private theorem eLpNorm_fourierCoeffSimpleFunc (g : SimpleFunc (AddCircle T) ℂ) (q : ℝ≥0∞) :
    eLpNorm (fourierCoeffSimpleFunc g) q Measure.count = eLpNorm (fourierCoeff g) q Measure.count :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

/-- The Hausdorff–Young inequality for simple functions on the circle. -/
private theorem eLpNorm_fourierCoeff_simpleFunc_le (g : SimpleFunc (AddCircle T) ℂ) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (fourierCoeff g) p.conjExponent Measure.count ≤ eLpNorm g p haarAddCircle := by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (μ := haarAddCircle)
    (p := p) (q := p.conjExponent) (T := fourierCoeffSimpleFunc) (M₀ := 1) (M₁ := 1)
    (fun g' ↦ ?_) (fun g' ↦ ?_)
    (ENNReal.two_le_conjExponent hp₂) g
  · simpa [eLpNorm_fourierCoeffSimpleFunc] using key
  · rw [eLpNorm_fourierCoeffSimpleFunc, ENNReal.coe_one, one_mul]
    exact eLpNorm_fourierCoeff_top_le _
  · rw [eLpNorm_fourierCoeffSimpleFunc, ENNReal.coe_one, one_mul,
      MemLp.eLpNorm_fourierCoeff_two_eq (SimpleFunc.memLp_of_isFiniteMeasure g' 2 haarAddCircle)]

end TauCeti.HausdorffYoung

namespace TauCeti

open HausdorffYoung in
/-- **The Hausdorff–Young inequality for Fourier series.** For `1 ≤ p ≤ 2` the Fourier
coefficients of a function `f` on the circle satisfy `‖f̂‖_{ℓ^{p'}(ℤ)} ≤ ‖f‖_{Lᵖ}`, where
`p' = p.conjExponent` is the conjugate exponent and `ℓ^{p'}(ℤ)` carries the counting measure. -/
theorem eLpNorm_fourierCoeff_le (f : AddCircle T → ℂ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (fourierCoeff f) p.conjExponent Measure.count ≤ eLpNorm f p haarAddCircle := by
  by_cases hf : Integrable f haarAddCircle
  swap
  · rw [fourierCoeff_eq_zero_of_not_integrable hf, eLpNorm_zero]
    exact bot_le
  rcases eq_or_ne (eLpNorm f p haarAddCircle) ∞ with h | h
  · rw [h]
    exact le_top
  -- Approximate `f` by simple functions; the `L¹` convergence makes the Fourier coefficients
  -- converge at every frequency, by the `ℓ^∞` bound.
  simpa using hf.eLpNorm_le_of_forall_simpleFunc (memLp_iff.2 h.lt_top)
    hp₁ (hp₂.trans_lt ENNReal.ofNat_lt_top).ne (C := 1) (fun _ _ ↦ .of_discrete)
    (fun g _ ↦ by simpa using eLpNorm_fourierCoeff_simpleFunc_le g hp₁ hp₂)
    fun g hg hg₁ ↦ ae_of_all _ fun k ↦ by
      rw [tendsto_iff_edist_tendsto_0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg₁ (fun _ ↦ bot_le)
        fun n ↦ ?_
      rw [eDist_eq_eNorm_sub, ← fourierCoeff_sub (hg n) hf]
      exact eNorm_fourierCoeff_le_eLpNorm_one _ k

end TauCeti

namespace MeasureTheory.MemLp

/-- For `1 ≤ p ≤ 2` the Fourier coefficients of a function in `Lᵖ` of the circle lie in
`ℓ^{p'}(ℤ)`, where `p' = p.conjExponent` is the conjugate exponent. -/
theorem memℓp_fourierCoeff {f : AddCircle T → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p AddCircle.haarAddCircle)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) : Memℓp (fourierCoeff f) p.conjExponent :=
  (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans (ENNReal.one_lt_conjExponent
    (hp₂.trans_lt ENNReal.ofNat_lt_top).ne)).ne').2
    ((TauCeti.eLpNorm_fourierCoeff_le f hp₁ hp₂).trans_lt hf.eLpNorm_lt_top)

end MeasureTheory.MemLp

/-! ### Young's inequality: from `ℓᵖ(ℤ)` to `L^{p'}` -/

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A trigonometric polynomial is bounded by the `ℓ¹` norm of its coefficients:
`‖∑_{n ∈ s} c n e_n‖_{L^∞} ≤ ‖c‖_{ℓ¹}`. -/
theorem eLpNorm_sum_fourier_smul_top_le (s : Finset ℤ) (c : ℤ → E) :
    eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, fourier n x • c n) ∞ haarAddCircle ≤
      eLpNorm c 1 Measure.count := by
  rw [eLpNorm_exponent_top (continuous_sum_fourier_smul s c).aestronglyMeasurable,
    eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_le_tsum s))
  rw [eNorm_smul, fourier_apply, Circle.eNorm_coe, one_mul]

end TauCeti

namespace TauCeti.HausdorffYoung

/-- A function on `ℤ` that vanishes off a finite set is a simple function. -/
private noncomputable def indicatorSimpleFunc (s : Finset ℤ) (c : ℤ → ℂ) : SimpleFunc ℤ ℂ where
  toFun := (s : Set ℤ).indicator c
  measurableSet_fiber' _ := .of_discrete
  finite_range' := ((s.finite_toSet.image c).insert 0).subset <| by
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ∈ s
    · simpa [hn] using Or.inr ⟨n, hn, rfl⟩
    · simp [hn]

private theorem coe_indicatorSimpleFunc (s : Finset ℤ) (c : ℤ → ℂ) :
    ⇑(indicatorSimpleFunc s c) = (s : Set ℤ).indicator c :=
  rfl

/-- The trigonometric polynomials `∑_{n ∈ s} c n e_n` with coefficients a simple function `c`,
as a linear map into almost-everywhere classes on the circle. It is the operator to which
Riesz–Thorin is applied. -/
private noncomputable def fourierSumSimpleFunc (s : Finset ℤ) :
    SimpleFunc ℤ ℂ →ₗ[ℂ] (AddCircle T →ₘ[haarAddCircle] ℂ) where
  toFun c := AEEqFun.mk (fun x ↦ ∑ n ∈ s, fourier n x • c n)
    (continuous_sum_fourier_smul s c).aestronglyMeasurable
  map_add' c d := by
    rw [AEEqFun.mk_add_mk]
    congr 1
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    rw [AEEqFun.smul_mk]
    congr 1
    ext x
    simp [Finset.mul_sum, mul_left_comm]

/-- The norms of `fourierSumSimpleFunc` are those of the trigonometric polynomials. -/
private theorem eLpNorm_fourierSumSimpleFunc (s : Finset ℤ) (c : SimpleFunc ℤ ℂ) (q : ℝ≥0∞) :
    eLpNorm (fourierSumSimpleFunc (T := T) s c) q haarAddCircle =
      eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, fourier n x • c n) q haarAddCircle :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

end TauCeti.HausdorffYoung

namespace TauCeti

open HausdorffYoung in
/-- **Young's inequality for trigonometric polynomials.** For `1 ≤ p ≤ 2` and every finite set
`s ⊆ ℤ`, `‖∑_{n ∈ s} c n e_n‖_{L^{p'}} ≤ ‖c‖_{ℓᵖ(ℤ)}`, where `p' = p.conjExponent` is the
conjugate exponent and `ℓᵖ(ℤ)` carries the counting measure. -/
theorem eLpNorm_sum_fourier_smul_le (s : Finset ℤ) (c : ℤ → ℂ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ 2) :
    eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, fourier n x • c n) p.conjExponent haarAddCircle ≤
      eLpNorm c p Measure.count := by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (μ := Measure.count)
    (p := p) (q := p.conjExponent) (T := fourierSumSimpleFunc (T := T) s) (M₀ := 1) (M₁ := 1)
    (fun d ↦ ?_) (fun d ↦ ?_)
    (ENNReal.two_le_conjExponent hp₂) (indicatorSimpleFunc s c)
  · -- The polynomial with coefficients `c` on `s` and `0` elsewhere is the same polynomial.
    have hsum : (fun x : AddCircle T ↦ ∑ n ∈ s, fourier n x • (s : Set ℤ).indicator c n) =
        fun x ↦ ∑ n ∈ s, fourier n x • c n :=
      funext fun x ↦ Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    rw [eLpNorm_fourierSumSimpleFunc, coe_indicatorSimpleFunc, hsum] at key
    simp only [NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at key
    exact key.trans (eLpNorm_indicator_le _ MeasurableSet.of_discrete.nullMeasurableSet)
  · rw [eLpNorm_fourierSumSimpleFunc, ENNReal.coe_one, one_mul]
    exact eLpNorm_sum_fourier_smul_top_le s d
  · -- Parseval's identity, since the coefficients of the polynomial are `d` on `s`.
    have h₂ := MemLp.eLpNorm_fourierCoeff_two_eq
      (ContinuousMap.memLp (haarAddCircle (T := T)) ℂ ⟨_, continuous_sum_fourier_smul s d⟩)
    rw [ContinuousMap.coe_mk, fourierCoeff_sum_fourier_smul] at h₂
    rw [eLpNorm_fourierSumSimpleFunc, ENNReal.coe_one, one_mul, ← h₂]
    exact eLpNorm_indicator_le _ MeasurableSet.of_discrete.nullMeasurableSet

end TauCeti

namespace Memℓp

/-- **The Hausdorff–Young inequality for Fourier series, in Young's form.** For `1 ≤ p ≤ 2`,
every sequence `c ∈ ℓᵖ(ℤ)` is the sequence of Fourier coefficients of a function `f` on the
circle, square integrable, with `‖f‖_{L^{p'}} ≤ ‖c‖_{ℓᵖ(ℤ)}`, where `p' = p.conjExponent` is the
conjugate exponent and `ℓᵖ(ℤ)` carries the counting measure. The function `f` is the sum in `L²`
of the Fourier series `∑ c n e_n`. -/
theorem exists_memLp_and_fourierCoeff_eq_and_eLpNorm_le {c : ℤ → ℂ} {p : ℝ≥0∞} (hc : Memℓp c p)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ f : AddCircle T → ℂ, MemLp f 2 haarAddCircle ∧ fourierCoeff f = c ∧
      eLpNorm f p.conjExponent haarAddCircle ≤ eLpNorm c p Measure.count := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  -- The `L²` function `F` with Fourier coefficients `c`.
  set F : Lp ℂ 2 (haarAddCircle (T := T)) := fourierBasis.repr.symm ⟨c, hc.of_exponent_ge hp₂⟩
  have hF : fourierCoeff F = c := funext fun n ↦ by
    rw [← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨F, Lp.memLp F, hF, ?_⟩
  -- The partial sums `G s` of its Fourier series converge to `F` in `L²`.
  set G : Finset ℤ → AddCircle T → ℂ := fun s x ↦ ∑ n ∈ s, fourier n x • c n
  have hG (s : Finset ℤ) :
      ⇑(∑ n ∈ s, fourierCoeff F n • fourierLp 2 n) =ᵐ[haarAddCircle] G s := by
    filter_upwards [Lp.coeFn_finsetSum s fun n ↦ fourierCoeff F n • fourierLp (T := T) 2 n,
      ae_all_iff.2 fun n : ℤ ↦ Lp.coeFn_smul (fourierCoeff F n) (fourierLp (T := T) 2 n),
      ae_all_iff.2 fun n : ℤ ↦ coeFn_fourierLp (T := T) 2 n] with x hx hsmul hfour
    rw [hx, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hsmul n, Pi.smul_apply, hfour n, hF, smul_eq_mul, smul_eq_mul, mul_comm]
  have hL2 : Tendsto (fun s ↦ eLpNorm (G s - ⇑F) 2 haarAddCircle) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ F).1 (hasSum_fourier_series_L2 F)).congr fun s ↦
      eLpNorm_congr_ae ((hG s).sub (ae_eq_refl _))
  -- Along a sequence of partial sums the convergence is almost everywhere; conclude by Fatou's
  -- lemma and Young's inequality for the partial sums.
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2).exists_seq_tendsto_ae'
  calc eLpNorm F p.conjExponent haarAddCircle
      ≤ atTop.liminf fun k ↦ eLpNorm (G (ns k)) p.conjExponent haarAddCircle :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun k ↦ (TauCeti.continuous_sum_fourier_smul (ns k) c).aestronglyMeasurable) _
          (Lp.aestronglyMeasurable F) hns
    _ ≤ atTop.liminf fun _ ↦ eLpNorm c p Measure.count :=
        liminf_le_liminf (Eventually.of_forall fun k ↦
          TauCeti.eLpNorm_sum_fourier_smul_le (ns k) c hp₁ hp₂)
    _ = eLpNorm c p Measure.count := liminf_const _

end Memℓp
