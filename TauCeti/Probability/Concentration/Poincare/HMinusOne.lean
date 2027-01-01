/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The `H⁻¹` norm of a function with respect to a measure

For a measure `μ` on a real normed space `E` and `f : E → ℝ`, the `H⁻¹(μ)` norm is

`‖f‖_{H⁻¹(μ)} = sup {∫ f g dμ : g ∈ C_c^∞(E), ∫ ‖∇g‖² dμ ≤ 1}`,

with values in `[0, ∞]`. It is the norm dual to the Dirichlet energy `∫ ‖∇g‖² dμ`, the energy
in the Poincaré inequality `MeasureTheory.Measure.PoincareInequality`. For an isotropic
log-concave probability measure, the `H⁻¹(μ)` norms of the coordinate functions bound the
variance of `‖x‖²` (Barthe and Klartag), and Chen and Klartag bound their sum of squares by
`2n`.

## Main declarations

* `MeasureTheory.Measure.hMinusOneNorm μ f`: the `H⁻¹(μ)` norm.
* `MeasureTheory.Measure.abs_integral_mul_le_toReal_hMinusOneNorm_mul_sqrt`: the duality
  inequality `|∫ f g dμ| ≤ ‖f‖_{H⁻¹(μ)} (∫ ‖∇g‖² dμ)^{1/2}` for every `g ∈ C_c^∞(E)`, when
  `‖f‖_{H⁻¹(μ)}` is finite.
* `MeasureTheory.Measure.hMinusOneNorm_eq_iSup_memLp`: in finite dimension, for a measure that
  is finite on compact sets and `f ∈ L²(μ)`, the supremum is unchanged when `g` ranges over the
  smooth functions with `g` and `‖∇g‖` in `L²(μ)`, the test class of
  `MeasureTheory.Measure.PoincareInequality`;
  `MeasureTheory.Measure.abs_integral_mul_le_toReal_hMinusOneNorm_mul_sqrt_of_memLp` is the
  duality inequality for that class, for any measure in finite dimension.
* `TauCeti.integral_norm_fderiv_const_mul_sq`: the Dirichlet energy of `c g` is `c²` times that
  of `g`.
* `MeasureTheory.Measure.hMinusOneNorm_eq_top_of_integral_ne_zero`: for a finite measure in
  finite dimension, the norm is infinite unless `∫ f dμ = 0`, since constants have zero energy.
  The norm is therefore used on mean-zero functions, where it is a seminorm:
  `MeasureTheory.Measure.hMinusOneNorm_const_smul` and `MeasureTheory.Measure.hMinusOneNorm_add_le`.
* `MeasureTheory.Measure.hMinusOneNorm_sq_eq_iSup`: the variational formula
  `‖f‖²_{H⁻¹(μ)} = sup_{g ∈ C_c^∞(E)} (2 ∫ f g dμ - ∫ ‖∇g‖² dμ)`.

## References

* F. Barthe and B. Klartag, *Spectral gaps, symmetries and log-concave perturbations*,
  Bull. Hellenic Math. Soc. **64** (2020), 1–31.
* Y. Chen and B. Klartag, *Digesting the proof of the sharp thin-shell inequality*,
  arXiv:2607.23307.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {f f' g : E → ℝ}

namespace TauCeti

/-- The Dirichlet energy of `c g` is `c²` times that of `g`. -/
theorem integral_norm_fderiv_const_mul_sq (c : ℝ) :
    ∫ x, ‖fderiv ℝ (fun y ↦ c * g y) x‖ ^ 2 ∂μ = c ^ 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  congr 1 with x
  have h : fderiv ℝ (fun y ↦ c * g y) x = c • fderiv ℝ g x :=
    congrFun (fderiv_const_smul_field (f := g) c) x
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end TauCeti

namespace MeasureTheory.Measure

/-- The `H⁻¹(μ)` norm of `f`: the supremum of `∫ f g dμ` over the smooth compactly supported
`g` with `∫ ‖∇g‖² dμ ≤ 1`, in `[0, ∞]`. It is infinite unless `f` has `μ`-mean zero, for a finite
measure in finite dimension (`MeasureTheory.Measure.hMinusOneNorm_eq_top_of_integral_ne_zero`). -/
def hMinusOneNorm (μ : Measure E) (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (g : E → ℝ) (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g)
    (_ : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ 1), ENNReal.ofReal (∫ x, f x * g x ∂μ)

theorem hMinusOneNorm_def (μ : Measure E) (f : E → ℝ) :
    μ.hMinusOneNorm f = ⨆ (g : E → ℝ) (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g)
      (_ : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ 1), ENNReal.ofReal (∫ x, f x * g x ∂μ) := (rfl)

/-- Every admissible test function bounds the `H⁻¹(μ)` norm from below. -/
theorem ofReal_integral_mul_le_hMinusOneNorm (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ 1) :
    ENNReal.ofReal (∫ x, f x * g x ∂μ) ≤ μ.hMinusOneNorm f := by
  rw [hMinusOneNorm_def]
  exact le_iSup_of_le g <| le_iSup_of_le hg <| le_iSup_of_le hc <| le_iSup_of_le he le_rfl

/-- The `H⁻¹(μ)` norm is at most `c` exactly when every admissible test function pairs with `f`
to at most `c`. -/
theorem hMinusOneNorm_le_iff {c : ℝ≥0∞} :
    μ.hMinusOneNorm f ≤ c ↔ ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ 1 → ENNReal.ofReal (∫ x, f x * g x ∂μ) ≤ c := by
  simp only [hMinusOneNorm_def, iSup_le_iff]

/-- A multiple `c g` of a test function with energy at most `1` after scaling pairs with `f` to
at most the `H⁻¹(μ)` norm. -/
private lemma mul_integral_mul_le_toReal_hMinusOneNorm (hN : μ.hMinusOneNorm f ≠ ⊤)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {c : ℝ}
    (hce : c ^ 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ 1) :
    c * ∫ x, f x * g x ∂μ ≤ (μ.hMinusOneNorm f).toReal := by
  have h := ofReal_integral_mul_le_hMinusOneNorm (f := f) (contDiff_const.mul hg) hc.mul_left
    ((TauCeti.integral_norm_fderiv_const_mul_sq c).trans_le hce)
  rw [ENNReal.ofReal_le_iff_le_toReal hN] at h
  simpa only [mul_left_comm (f _), integral_const_mul] using h

/-- The pairing with a test function is bounded by the `H⁻¹(μ)` norm times the square root of its
energy. A test function of zero energy pairs with `f` to at most `0`, since all its multiples are
admissible. -/
private lemma integral_mul_le_toReal_hMinusOneNorm_mul_sqrt (hN : μ.hMinusOneNorm f ≠ ⊤)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ x, f x * g x ∂μ ≤ (μ.hMinusOneNorm f).toReal * √(∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) := by
  have he0 : 0 ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  rcases he0.eq_or_lt with he | he
  · rw [← he, Real.sqrt_zero, mul_zero]
    by_contra! hp
    have h := mul_integral_mul_le_toReal_hMinusOneNorm hN hg hc
      (c := ((μ.hMinusOneNorm f).toReal + 1) / ∫ x, f x * g x ∂μ)
      (by rw [← he, mul_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ hp.ne'] at h
    linarith
  · have hs := Real.sqrt_pos.2 he
    have h := mul_integral_mul_le_toReal_hMinusOneNorm hN hg hc (c := (√_)⁻¹)
      (by rw [inv_pow, Real.sq_sqrt he.le, inv_mul_cancel₀ he.ne'])
    rwa [inv_mul_le_iff₀ hs, mul_comm] at h

/-- **Duality inequality.** For a smooth compactly supported `g`,
`|∫ f g dμ| ≤ ‖f‖_{H⁻¹(μ)} (∫ ‖∇g‖² dμ)^{1/2}` when the `H⁻¹(μ)` norm of `f` is finite. -/
theorem abs_integral_mul_le_toReal_hMinusOneNorm_mul_sqrt (hN : μ.hMinusOneNorm f ≠ ⊤)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    |∫ x, f x * g x ∂μ| ≤ (μ.hMinusOneNorm f).toReal * √(∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) := by
  refine abs_le.2 ⟨?_, integral_mul_le_toReal_hMinusOneNorm_mul_sqrt hN hg hc⟩
  have h := integral_mul_le_toReal_hMinusOneNorm_mul_sqrt hN hg.neg hc.neg
  simp only [fderiv_fun_neg, norm_neg, mul_neg, integral_neg] at h
  linarith

/-- The `H⁻¹(μ)` norm of `-f` is that of `f`. -/
@[simp]
theorem hMinusOneNorm_neg : μ.hMinusOneNorm (-f) = μ.hMinusOneNorm f := by
  have key (u : E → ℝ) : μ.hMinusOneNorm (-u) ≤ μ.hMinusOneNorm u :=
    hMinusOneNorm_le_iff.2 fun g hg hc he ↦ by
      have h := ofReal_integral_mul_le_hMinusOneNorm (f := u) hg.neg hc.neg
        (by simpa only [fderiv_fun_neg, norm_neg] using he)
      simpa only [Pi.neg_apply, neg_mul, mul_neg] using h
  exact le_antisymm (key f) (by simpa only [neg_neg] using key (-f))

/-- The `H⁻¹(μ)` norm of the zero function is `0`. -/
@[simp]
theorem hMinusOneNorm_zero : μ.hMinusOneNorm 0 = 0 :=
  le_antisymm (hMinusOneNorm_le_iff.2 fun g _ _ _ ↦ by simp) bot_le

/-- The `H⁻¹(μ)` norm depends only on the `μ`-a.e. class of `f`. -/
theorem hMinusOneNorm_congr_ae (h : f =ᵐ[μ] f') : μ.hMinusOneNorm f = μ.hMinusOneNorm f' := by
  simp only [hMinusOneNorm_def]
  refine iSup_congr fun g ↦ ?_
  rw [integral_congr_ae (h.mono fun x hx ↦ by simp only [hx] :
    (fun x ↦ f x * g x) =ᵐ[μ] fun x ↦ f' x * g x)]

/-- The `H⁻¹(μ)` norm is absolutely homogeneous. -/
theorem hMinusOneNorm_const_smul (c : ℝ) : μ.hMinusOneNorm (c • f) = ‖c‖ₑ * μ.hMinusOneNorm f := by
  have key {c : ℝ} (hc : 0 ≤ c) : μ.hMinusOneNorm (c • f) = ‖c‖ₑ * μ.hMinusOneNorm f := by
    simp only [hMinusOneNorm_def, ENNReal.mul_iSup, Real.eNorm_eq_ofReal hc,
      ← ENNReal.ofReal_mul hc, ← integral_const_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rcases le_total 0 c with hc | hc
  · exact key hc
  · rw [← eNorm_neg, ← key (neg_nonneg.2 hc), neg_smul, hMinusOneNorm_neg]

variable [OpensMeasurableSpace E] in
/-- The triangle inequality for the `H⁻¹(μ)` norm of locally integrable functions. -/
theorem hMinusOneNorm_add_le (hf : LocallyIntegrable f μ) (hf' : LocallyIntegrable f' μ) :
    μ.hMinusOneNorm (f + f') ≤ μ.hMinusOneNorm f + μ.hMinusOneNorm f' := by
  refine hMinusOneNorm_le_iff.2 fun g hg hc he ↦ ?_
  have hi (u : E → ℝ) (hu : LocallyIntegrable u μ) : Integrable (fun x ↦ u x * g x) μ := by
    simpa only [smul_eq_mul] using hu.integrable_smul_right_of_hasCompactSupport hg.continuous hc
  simp only [Pi.add_apply, add_mul, integral_add (hi f hf) (hi f' hf')]
  exact (ENNReal.ofReal_add_le).trans (add_le_add (ofReal_integral_mul_le_hMinusOneNorm hg hc he)
    (ofReal_integral_mul_le_hMinusOneNorm hg hc he))

/-- **Variational formula** for the `H⁻¹(μ)` norm:
`‖f‖²_{H⁻¹(μ)} = sup_{g ∈ C_c^∞(E)} (2 ∫ f g dμ - ∫ ‖∇g‖² dμ)`, in `[0, ∞]`. When `f g` and
`‖∇g‖²` are integrable, the expression under the supremum is `∫ (2 f g - ‖∇g‖²) dμ`. For a Borel
measure `μ` that is finite on compact sets and a locally integrable `f`, this holds for every
`g ∈ C_c^∞(E)`. -/
theorem hMinusOneNorm_sq_eq_iSup :
    μ.hMinusOneNorm f ^ 2 = ⨆ (g : E → ℝ) (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g),
      ENNReal.ofReal (2 * ∫ x, f x * g x ∂μ - ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) := by
  set V := ⨆ (g : E → ℝ) (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g),
    ENNReal.ofReal (2 * ∫ x, f x * g x ∂μ - ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)
  apply le_antisymm
  · -- For an admissible `g` with `p = ∫ f g > 0`, the test function `p g` gives at least `p²`.
    have hsq (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
        (he : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ 1) :
        ENNReal.ofReal ((∫ x, f x * g x ∂μ) ^ 2) ≤ V := by
      set p := ∫ x, f x * g x ∂μ
      refine le_iSup_of_le (fun y ↦ p * g y) <| le_iSup_of_le (contDiff_const.mul hg) <|
        le_iSup_of_le hc.mul_left <| ENNReal.ofReal_le_ofReal ?_
      rw [TauCeti.integral_norm_fderiv_const_mul_sq]
      simp only [mul_left_comm (f _), integral_const_mul]
      nlinarith [sq_nonneg p]
    rcases eq_or_ne V ⊤ with hV | hV
    · exact hV ▸ le_top
    have hN : μ.hMinusOneNorm f ≤ ENNReal.ofReal √V.toReal :=
      hMinusOneNorm_le_iff.2 fun g hg hc he ↦ ENNReal.ofReal_le_ofReal <|
        (le_abs_self _).trans <| Real.abs_le_sqrt <|
          (ENNReal.ofReal_le_iff_le_toReal hV).1 (hsq g hg hc he)
    calc μ.hMinusOneNorm f ^ 2 ≤ ENNReal.ofReal √V.toReal ^ 2 := by gcongr
      _ = V := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hV]
  · -- `2 p - e ≤ 2 ‖f‖ √e - e ≤ ‖f‖²` by the duality inequality.
    simp only [V, iSup_le_iff]
    intro g hg hc
    rcases eq_or_ne (μ.hMinusOneNorm f) ⊤ with hN | hN
    · simp [hN]
    have h := (le_abs_self _).trans (abs_integral_mul_le_toReal_hMinusOneNorm_mul_sqrt hN hg hc)
    have he : 0 ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ((μ.hMinusOneNorm f).toReal - √(∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)),
      Real.sq_sqrt he]

section FiniteDimensional

variable [FiniteDimensional ℝ E] [OpensMeasurableSpace E]

/-- **Duality inequality for smooth test functions with finite energy.** In finite dimension, for
`f ∈ L²(μ)` and a smooth `g` with `g` and `‖∇g‖` in `L²(μ)`,
`|∫ f g dμ| ≤ ‖f‖_{H⁻¹(μ)} (∫ ‖∇g‖² dμ)^{1/2}` when the norm of `f` is finite. -/
theorem abs_integral_mul_le_toReal_hMinusOneNorm_mul_sqrt_of_memLp
    (hN : μ.hMinusOneNorm f ≠ ⊤) (hf : MemLp f 2 μ)
    (hg : ContDiff ℝ ∞ g) (hg2 : MemLp g 2 μ) (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (μ.hMinusOneNorm f).toReal * √(∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) := by
  -- Approximate `g` by the cutoffs `g(x) χ(x / r)`, which are dominated by `g`.
  have hmem := TauCeti.memLp_iteratedFDeriv_le_one (𝕜 := ℝ) hg2
    ((memLp_norm_iff (hg.continuous_fderiv (by simp)).aestronglyMeasurable).1 hdg)
  obtain ⟨u, hu, hbd, humem, hlim, hpt⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le (μ := μ)
      ENNReal.ofNat_ne_top (m := ⊤) hg 1 le_top hmem
  -- The pairings converge by dominated convergence, with `|f u n| ≤ |f g|`.
  have hpair : Tendsto (fun n ↦ ∫ x, f x * u n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x * g x‖)
      (fun n ↦ hf.aestronglyMeasurable.mul (hu n).1.continuous.aestronglyMeasurable)
      (hf.integrable_mul hg2).norm (fun n ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ (hpt x).const_mul (f x))
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd n x) (norm_nonneg (f x))
  have henergy : Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)) := by
    simpa only [norm_iteratedFDeriv_one] using tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
      (hmem 1 le_rfl) (fun n ↦ humem n 1 le_rfl) (hlim 1 le_rfl)
  exact le_of_tendsto_of_tendsto' hpair.abs (tendsto_const_nhds.mul henergy.sqrt) fun n ↦
    abs_integral_mul_le_toReal_hMinusOneNorm_mul_sqrt hN (hu n).1 (hu n).2

/-- A smooth `g` with `g` and `‖∇g‖` in `L²(μ)` and energy at most `1` bounds the `H⁻¹(μ)` norm
of `f ∈ L²(μ)` from below, in finite dimension. -/
theorem ofReal_integral_mul_le_hMinusOneNorm_of_memLp
    (hf : MemLp f 2 μ) (hg : ContDiff ℝ ∞ g) (hg2 : MemLp g 2 μ)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) (he : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ 1) :
    ENNReal.ofReal (∫ x, f x * g x ∂μ) ≤ μ.hMinusOneNorm f := by
  rcases eq_or_ne (μ.hMinusOneNorm f) ⊤ with hN | hN
  · exact hN ▸ le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hN]
  calc ∫ x, f x * g x ∂μ ≤ |∫ x, f x * g x ∂μ| := le_abs_self _
    _ ≤ (μ.hMinusOneNorm f).toReal * √(∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) :=
      abs_integral_mul_le_toReal_hMinusOneNorm_mul_sqrt_of_memLp hN hf hg hg2 hdg
    _ ≤ (μ.hMinusOneNorm f).toReal * 1 := by
      gcongr
      exact Real.sqrt_le_one.2 he
    _ = _ := mul_one _

/-- In finite dimension, for a measure finite on compact sets and `f ∈ L²(μ)`, the `H⁻¹(μ)` norm
is also the supremum over the smooth `g` with `g` and `‖∇g‖` in `L²(μ)`, the test class of
`MeasureTheory.Measure.PoincareInequality`. -/
theorem hMinusOneNorm_eq_iSup_memLp [IsFiniteMeasureOnCompacts μ] (hf : MemLp f 2 μ) :
    μ.hMinusOneNorm f = ⨆ (g : E → ℝ) (_ : ContDiff ℝ ∞ g) (_ : MemLp g 2 μ)
      (_ : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) (_ : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ 1),
        ENNReal.ofReal (∫ x, f x * g x ∂μ) := by
  refine le_antisymm (hMinusOneNorm_le_iff.2 fun g hg hc he ↦ ?_) ?_
  · exact le_iSup_of_le g <| le_iSup_of_le hg <|
      le_iSup_of_le (hg.continuous.memLp_of_hasCompactSupport hc) <|
      le_iSup_of_le ((hg.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport
        (hc.fderiv ℝ).norm) <| le_iSup_of_le he le_rfl
  · simp only [iSup_le_iff]
    exact fun g hg hg2 hdg he ↦ ofReal_integral_mul_le_hMinusOneNorm_of_memLp hf hg hg2 hdg he

/-- For a finite measure in finite dimension, the `H⁻¹(μ)` norm of `f` is infinite unless
`∫ f dμ = 0`. -/
theorem hMinusOneNorm_eq_top_of_integral_ne_zero [IsFiniteMeasure μ] (h : ∫ x, f x ∂μ ≠ 0) :
    μ.hMinusOneNorm f = ⊤ := by
  -- Smooth compactly supported functions approximate the constant `1` with energy tending to `0`.
  by_contra hN
  have hf := Integrable.of_integral_ne_zero h
  have hmem := TauCeti.memLp_iteratedFDeriv_le_one (𝕜 := ℝ)
    (memLp_const (1 : ℝ) : MemLp (fun _ : E ↦ (1 : ℝ)) 2 μ)
    (by simpa only [fderiv_fun_const] using memLp_const (0 : E →L[ℝ] ℝ))
  obtain ⟨u, hu, hbd, humem, hlim, hpt⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le (μ := μ)
      ENNReal.ofNat_ne_top (m := ⊤) (contDiff_const (c := (1 : ℝ))) 1 le_top hmem
  -- The pairings converge to `∫ f dμ` by dominated convergence, with `|f u n| ≤ |f|`.
  have hpair : Tendsto (fun n ↦ ∫ x, f x * u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    have h := tendsto_integral_of_dominated_convergence (F := fun n x ↦ f x * u n x) (fun x ↦ ‖f x‖)
      (fun n ↦ hf.aestronglyMeasurable.mul (hu n).1.continuous.aestronglyMeasurable) hf.norm
      (fun n ↦ .of_forall fun x ↦ by
        simpa only [norm_mul, norm_one, mul_one] using
          mul_le_mul_of_nonneg_left (hbd n x) (norm_nonneg (f x)))
      (.of_forall fun x ↦ by simpa only [mul_one] using (hpt x).const_mul (f x))
    simpa only using h
  -- The energies tend to `0`, since the derivative of the constant vanishes.
  have henergy : Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl)
      (fun n ↦ humem n 1 le_rfl) (hlim 1 le_rfl)
    simpa only [norm_iteratedFDeriv_one, iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero] using h
  have hzero := le_of_tendsto_of_tendsto' hpair.abs
    (by simpa only [Real.sqrt_zero, mul_zero] using tendsto_const_nhds.mul henergy.sqrt) fun n ↦
      abs_integral_mul_le_toReal_hMinusOneNorm_mul_sqrt (f := f) hN (hu n).1 (hu n).2
  exact h (abs_nonpos_iff.1 hzero)

end FiniteDimensional

end MeasureTheory.Measure
