/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# The Hausdorff–Young inequality on the torus

On the unit torus `UnitAddTorus d = (ℝ / ℤ)ᵈ`, for a finite index type `d`, with its Haar
probability measure, the Fourier coefficients `f̂ n = ∫ e_{-n} f` and the trigonometric
polynomials `∑ c n eₙ` exchange `Lᵖ` and `ℓ^{p'}(ℤᵈ)`, for `1 ≤ p ≤ 2` and the conjugate exponent
`p'` (`1 / p + 1 / p' = 1`), with constant one. Sequences on `ℤᵈ` are measured by the `Lᵖ`
seminorms of the counting measure, which are the `ℓᵖ` norms
(`MeasureTheory.eLpNorm_count_eq_tsum`).

* **Hausdorff's inequality** `‖f̂‖_{ℓ^{p'}(ℤᵈ)} ≤ ‖f‖_{Lᵖ}`
  (`TauCeti.UnitAddTorus.eLpNorm_mFourierCoeff_le`). No hypothesis on `f` is needed. In particular
  the Fourier coefficients of `f ∈ Lᵖ` lie in `ℓ^{p'}` (`MeasureTheory.MemLp.memℓp_mFourierCoeff`).
* **Young's inequality** `‖∑_{n ∈ s} c n eₙ‖_{L^{p'}} ≤ ‖c‖_{ℓᵖ(ℤᵈ)}` for trigonometric
  polynomials (`TauCeti.UnitAddTorus.eLpNorm_sum_mFourier_smul_le`).

They are the scalar case of the Fourier coefficient bound `Lᵖ(𝕋ᵈ; X) → ℓ^{p'}(ℤᵈ; X)` and the
synthesis bound `ℓᵖ(ℤᵈ; X) → L^{p'}(𝕋ᵈ; X)` that define Fourier type on the torus and on the
lattice `ℤᵈ` for a Banach space `X`. For a single coordinate they correspond, under the
identification of `𝕋¹` with the circle, to the inequalities on the circle
(`TauCeti.eLpNorm_fourierCoeff_le` and `TauCeti.eLpNorm_sum_fourier_smul_le`).

## The argument

Both inequalities interpolate two endpoints by the Riesz–Thorin theorem between the bounds
`L¹ → L^∞` and `L² → L²` (`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le`), stated for
linear maps on simple functions. At `p = 1` they are the trivial bounds
`‖f̂‖_{ℓ^∞} ≤ ‖f‖_{L¹}` (`TauCeti.UnitAddTorus.eLpNorm_mFourierCoeff_top_le`) and
`‖∑ c n eₙ‖_{L^∞} ≤ ‖c‖_{ℓ¹}` (`TauCeti.UnitAddTorus.eLpNorm_sum_mFourier_smul_top_le`), since
`|eₙ| = 1`. At `p = 2` they are Parseval's identity for the Fourier basis of `L²(𝕋ᵈ)`
(`MeasureTheory.MemLp.eLpNorm_mFourierCoeff_two_eq`).

For Hausdorff's inequality the map sends a simple function on the torus to its Fourier
coefficients; the Haar measure is finite, so simple functions are integrable and the coefficients
are linear on them. An integrable `f` is the limit in `L¹` of simple functions `gₖ` with
`‖gₖ‖_p → ‖f‖_p`; the `ℓ^∞` bound makes `ĝₖ → f̂` at every frequency, and Fatou's lemma for the
`ℓ^{p'}` norms passes the inequality to the limit
(`MeasureTheory.MemLp.eLpNorm_le_of_forall_simpleFunc`).
For Young's inequality the map sends a simple sequence `c` to the trigonometric polynomial
`∑_{n ∈ s} c n eₙ` over a fixed finite set `s`, whose Fourier coefficients are `c` on `s`.

## References

* F. Hausdorff, *Eine Ausdehnung des Parsevalschen Satzes über Fourierreihen*, Math. Z. 16
  (1923).
* W. H. Young, *On the determination of the summability of a function by means of its Fourier
  constants*, Proc. London Math. Soc. 12 (1913).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Chapter 3 (Fourier series on `𝕋ⁿ`) and
  Theorem 1.3.4 (Riesz–Thorin).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.4, on Fourier type, whose scalar case on the torus these inequalities are.
-/

public section

open MeasureTheory Filter Topology Set UnitAddTorus
open scoped ENNReal NNReal

variable {d : Type*} [Fintype d]

namespace TauCeti.UnitAddTorus

/-! ### Hausdorff's inequality: from `Lᵖ(𝕋ᵈ)` to `ℓ^{p'}(ℤᵈ)` -/

/-- The Fourier coefficients of simple functions on the torus, as a linear map into
almost-everywhere classes of families on `ℤᵈ` for the counting measure. It is the operator to
which Riesz–Thorin is applied. -/
private noncomputable def mFourierCoeffSimpleFunc :
    SimpleFunc (UnitAddTorus d) ℂ →ₗ[ℂ] ((d → ℤ) →ₘ[Measure.count] ℂ) where
  toFun g := AEEqFun.mk (mFourierCoeff g) .of_discrete
  map_add' g h := by
    rw [AEEqFun.mk_add_mk, FunLike.coe_add]
    congr 1
    exact funext (mFourierCoeff_add (SimpleFunc.integrable_of_isFiniteMeasure g)
      (SimpleFunc.integrable_of_isFiniteMeasure h))
  map_smul' c g := by
    rw [AEEqFun.smul_mk, FunLike.coe_smul]
    congr 1
    exact funext (mFourierCoeff_smul c g)

/-- The norms of `mFourierCoeffSimpleFunc` are those of the Fourier coefficients. -/
private theorem eLpNorm_mFourierCoeffSimpleFunc (g : SimpleFunc (UnitAddTorus d) ℂ) (q : ℝ≥0∞) :
    eLpNorm (mFourierCoeffSimpleFunc g) q Measure.count =
      eLpNorm (mFourierCoeff g) q Measure.count :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

/-- The Hausdorff–Young inequality for simple functions on the torus. -/
private theorem eLpNorm_mFourierCoeff_simpleFunc_le (g : SimpleFunc (UnitAddTorus d) ℂ)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (mFourierCoeff g) p.conjExponent Measure.count ≤ eLpNorm g p volume := by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (μ := volume)
    (p := p) (q := p.conjExponent) (T := mFourierCoeffSimpleFunc) (M₀ := 1) (M₁ := 1)
    (fun g' ↦ ?_) (fun g' ↦ ?_) (ENNReal.two_le_conjExponent hp₂) g
  · simpa [eLpNorm_mFourierCoeffSimpleFunc] using key
  · rw [eLpNorm_mFourierCoeffSimpleFunc, ENNReal.coe_one, one_mul]
    exact eLpNorm_mFourierCoeff_top_le _
  · rw [eLpNorm_mFourierCoeffSimpleFunc, ENNReal.coe_one, one_mul,
      MemLp.eLpNorm_mFourierCoeff_two_eq (SimpleFunc.memLp_of_isFiniteMeasure g' 2 volume)]

/-- **The Hausdorff–Young inequality on the torus.** For `1 ≤ p ≤ 2` the Fourier coefficients of
a function `f` on the torus `𝕋ᵈ` satisfy `‖f̂‖_{ℓ^{p'}(ℤᵈ)} ≤ ‖f‖_{Lᵖ}`, where
`p' = p.conjExponent` is the conjugate exponent and `ℓ^{p'}(ℤᵈ)` carries the counting measure. -/
theorem eLpNorm_mFourierCoeff_le (f : UnitAddTorus d → ℂ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ 2) :
    eLpNorm (mFourierCoeff f) p.conjExponent Measure.count ≤ eLpNorm f p volume := by
  by_cases hf : Integrable f
  swap
  · -- On the torus, of measure one, a function that is not integrable is not in `Lᵖ`, `1 ≤ p`.
    have htop : eLpNorm f p volume = ∞ := by
      by_contra h
      exact hf (((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp₁)).2
        (lt_top_iff_ne_top.2 h)).integrable hp₁)
    simp [htop]
  -- Approximate `f` by simple functions; the `L¹` convergence makes the Fourier coefficients
  -- converge at every frequency, by the `ℓ^∞` bound.
  simpa using (memLp_one_iff_integrable.2 hf).eLpNorm_le_of_forall_simpleFunc
    ENNReal.one_ne_top (C := 1)
    (fun g _ ↦ by simpa using eLpNorm_mFourierCoeff_simpleFunc_le g hp₁ hp₂)
    fun g hg hg₁ ↦ ae_of_all _ fun k ↦ by
      rw [tendsto_iff_edist_tendsto_0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg₁ (fun _ ↦ bot_le)
        fun n ↦ ?_
      rw [eDist_eq_eNorm_sub, ← mFourierCoeff_sub (memLp_one_iff_integrable.1 (hg n)) hf]
      exact eNorm_mFourierCoeff_le_eLpNorm_one _ k

end TauCeti.UnitAddTorus

namespace MeasureTheory.MemLp

/-- For `1 ≤ p ≤ 2` the Fourier coefficients of a function in `Lᵖ` of the torus `𝕋ᵈ` lie in
`ℓ^{p'}(ℤᵈ)`, where `p' = p.conjExponent` is the conjugate exponent. -/
theorem memℓp_mFourierCoeff {f : UnitAddTorus d → ℂ} {p : ℝ≥0∞} (hf : MemLp f p volume)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) : Memℓp (mFourierCoeff f) p.conjExponent :=
  (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans (ENNReal.one_lt_conjExponent
    (hp₂.trans_lt ENNReal.ofNat_lt_top).ne)).ne').2
    ((TauCeti.UnitAddTorus.eLpNorm_mFourierCoeff_le f hp₁ hp₂).trans_lt hf.eLpNorm_lt_top)

end MeasureTheory.MemLp

/-! ### Young's inequality: from `ℓᵖ(ℤᵈ)` to `L^{p'}(𝕋ᵈ)` -/

namespace TauCeti.UnitAddTorus

/-- The trigonometric polynomials `∑_{n ∈ s} c n eₙ` with coefficients a simple function `c`,
as a linear map into almost-everywhere classes on the torus. It is the operator to which
Riesz–Thorin is applied. -/
private noncomputable def sumMFourierSimpleFunc (s : Finset (d → ℤ)) :
    SimpleFunc (d → ℤ) ℂ →ₗ[ℂ] (UnitAddTorus d →ₘ[volume] ℂ) where
  toFun c := AEEqFun.mk (fun x ↦ ∑ n ∈ s, mFourier n x • c n)
    (Continuous.aestronglyMeasurable (by fun_prop))
  map_add' c c' := by
    rw [AEEqFun.mk_add_mk]
    congr 1
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    rw [AEEqFun.smul_mk]
    congr 1
    ext x
    simp [Finset.mul_sum, mul_left_comm]

/-- The norms of `sumMFourierSimpleFunc` are those of the trigonometric polynomials. -/
private theorem eLpNorm_sumMFourierSimpleFunc (s : Finset (d → ℤ)) (c : SimpleFunc (d → ℤ) ℂ)
    (q : ℝ≥0∞) :
    eLpNorm (sumMFourierSimpleFunc s c) q volume =
      eLpNorm (fun x : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n x • c n) q volume :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

/-- **Young's inequality for trigonometric polynomials on the torus.** For `1 ≤ p ≤ 2` and every
finite set `s ⊆ ℤᵈ`, `‖∑_{n ∈ s} c n eₙ‖_{L^{p'}} ≤ ‖c‖_{ℓᵖ(ℤᵈ)}`, where `p' = p.conjExponent`
is the conjugate exponent and `ℓᵖ(ℤᵈ)` carries the counting measure. -/
theorem eLpNorm_sum_mFourier_smul_le (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (fun x : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n x • c n) p.conjExponent volume ≤
      eLpNorm c p Measure.count := by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (μ := Measure.count)
    (p := p) (q := p.conjExponent) (T := sumMFourierSimpleFunc s) (M₀ := 1) (M₁ := 1)
    (fun c' ↦ ?_) (fun c' ↦ ?_) (ENNReal.two_le_conjExponent hp₂)
    (SimpleFunc.finsetIndicator s c)
  · -- The polynomial with coefficients `c` on `s` and `0` elsewhere is the same polynomial.
    have hsum : (fun x : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n x • (s : Set (d → ℤ)).indicator c n) =
        fun x ↦ ∑ n ∈ s, mFourier n x • c n :=
      funext fun x ↦ Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    rw [eLpNorm_sumMFourierSimpleFunc, SimpleFunc.coe_finsetIndicator, hsum] at key
    simp only [NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at key
    exact key.trans (eLpNorm_indicator_le _ MeasurableSet.of_discrete.nullMeasurableSet)
  · rw [eLpNorm_sumMFourierSimpleFunc, ENNReal.coe_one, one_mul]
    exact eLpNorm_sum_mFourier_smul_top_le s c'
  · -- Parseval's identity, since the coefficients of the polynomial are `c'` on `s`.
    have hcont : Continuous fun x : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n x • c' n := by fun_prop
    have h₂ := MemLp.eLpNorm_mFourierCoeff_two_eq (ContinuousMap.memLp (μ := volume) (p := 2) ℂ
      ⟨_, hcont⟩)
    have hcoeff : mFourierCoeff (fun x : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n x • c' n) =
        (s : Set (d → ℤ)).indicator c' :=
      funext fun m ↦ by
        simp only [mFourierCoeff_sum_mFourier_smul, Set.indicator_apply, Finset.mem_coe]
    rw [ContinuousMap.coe_mk, hcoeff] at h₂
    rw [eLpNorm_sumMFourierSimpleFunc, ENNReal.coe_one, one_mul, ← h₂]
    exact eLpNorm_indicator_le _ MeasurableSet.of_discrete.nullMeasurableSet

end TauCeti.UnitAddTorus
