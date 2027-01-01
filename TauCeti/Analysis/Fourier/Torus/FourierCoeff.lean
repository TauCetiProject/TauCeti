/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Fourier coefficients of trigonometric series on the torus

On the unit torus `UnitAddTorus d = (ℝ / ℤ)^d` the Fourier coefficients are linear in the function.
The monomials `mFourier n` are orthonormal, so the Fourier coefficients of the monomial `mFourier n`
are the Kronecker delta at `n`, those of an absolutely convergent trigonometric series
`∑' n, mFourier n • c n` with values in a complex Banach space are its coefficients `c`, and those
of a trigonometric polynomial `∑ n ∈ s, mFourier n • c n` are `c` on `s` and zero elsewhere.
On `Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`, for the product of the Haar probability measures on the circle factors,
each Fourier coefficient is a continuous linear functional of norm at most one.

## Main declarations

* `UnitAddTorus.mFourierCoeff_add`, `UnitAddTorus.mFourierCoeff_smul`,
  `UnitAddTorus.mFourierCoeff_sub` and `UnitAddTorus.mFourierCoeff_zero`: the coefficients are
  linear in the function.
* `ContinuousLinearMap.map_mFourierCoeff`: a continuous linear map commutes with taking Fourier
  coefficients.
* `ContinuousLinearMap.finsupp_sum_apply_mFourierCoeff`: pairing the Fourier coefficients with
  finitely many vectors through a continuous bilinear form is integrating against a trigonometric
  polynomial.
* `TauCeti.UnitAddTorus.mFourierCoeff_mFourier`: the Fourier coefficients of a monomial.
* `TauCeti.UnitAddTorus.mFourierCoeff_tsum_mFourier_smul`: the Fourier coefficients of an
  absolutely convergent trigonometric series, with the scalar form
  `TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier`.
* `TauCeti.UnitAddTorus.mFourierCoeff_sum_mFourier_smul`: the Fourier coefficients of a
  trigonometric polynomial, with the scalar forms
  `TauCeti.UnitAddTorus.mFourierCoeff_sum_mFourier_mul` and
  `TauCeti.UnitAddTorus.mFourierCoeff_sum_mul_mFourier`.
* `TauCeti.UnitAddTorus.mFourierCoeff_congr_ae`: the Fourier coefficients only depend on the
  almost-everywhere class of the function.
* `TauCeti.UnitAddTorus.isProbabilityMeasure_volume`: the product of the Haar probability measures
  on the circle factors is a probability measure on the torus.
* `TauCeti.UnitAddTorus.norm_mFourierCoeff_le_norm`: `‖f̂(n)‖ ≤ ‖f‖` in `Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`.
* `TauCeti.UnitAddTorus.mFourierCoeffCLM`: the `n`-th Fourier coefficient as a continuous linear
  functional on `Lᵖ(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.mFourierCoeffLpₗ`: all Fourier coefficients on `Lᵖ(𝕋ᵈ)` together, as a
  linear map to the formal Fourier series `ℤᵈ → ℂ`.
* `TauCeti.UnitAddTorus.mFourierCoeffContinuousMapCLM`: the `n`-th Fourier coefficient as a
  continuous linear functional of norm at most one on `C(𝕋ᵈ, ℂ)` with the supremum norm.
* `TauCeti.UnitAddTorus.hasSum_mFourierCoeff_mul`: the Fourier coefficients of the product of a
  continuous function with summable coefficients and an integrable function are the convolution
  of their coefficients.
* `TauCeti.UnitAddTorus.coeFn_sum_smul_mFourierLp` and
  `TauCeti.UnitAddTorus.mFourierCoeff_sum_smul_mFourierLp`: a trigonometric polynomial in
  `Lᵖ(𝕋ᵈ)` as a function, and its Fourier coefficients.
* `TauCeti.UnitAddTorus.exists_ae_eq_finsupp_sum_mFourier_smul_of_mem_span`: every element of the
  span of the vector-valued modes `t ↦ eₙ(t) x` in `Lᵖ(𝕋ᵈ; E)` is a trigonometric polynomial.
* `TauCeti.UnitAddTorus.norm_sum_smul_mFourierLp_add`: multiplying a trigonometric polynomial by
  a monomial `eₘ` preserves its `Lᵖ` norm.
* `TauCeti.UnitAddTorus.norm_mFourierLp`: every monomial `eₙ` has norm `1` in `Lᵖ(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.mFourierLp_zero`: the monomial `e₀` is the constant `1` in `Lᵖ(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.continuous_tsum_mul_mFourier` and
  `TauCeti.UnitAddTorus.memLp_tsum_mul_mFourier`: every scalar trigonometric series `∑ₙ b(n) eₙ` is
  continuous and lies in every `Lᵖ(𝕋ᵈ)`, since its sum is `0` unless `b` is absolutely summable.
* `TauCeti.UnitAddTorus.mFourierCoeff_tsum_ofReal_mul_mul_mFourier` and
  `TauCeti.UnitAddTorus.coeFn_tsum_ofReal_mul_smul_mFourierLp`: multiplying a formal Fourier series
  `c` by a finitely supported real symbol `m` gives the trigonometric polynomial
  `∑ₙ m(n) c(n) eₙ`, with Fourier coefficients `m(n) c(n)`;
  `TauCeti.UnitAddTorus.tsum_ofReal_mul_mul_mFourier_eq_sum` writes it as a finite sum.
* `TauCeti.UnitAddTorus.integral_inner_tsum_ofReal_mul_mul_mFourier` and
  `TauCeti.UnitAddTorus.integral_inner_tsum_ofReal_mul_mFourierCoeff_mul_mFourier_comm`: its
  pairing with an integrable function, and the symmetry `∫ ⟪m(D) f, g⟫ = ∫ ⟪f, m(D) g⟫`.
* `TauCeti.UnitAddTorus.mFourierCoeff_zero_eq_integral`,
  `TauCeti.UnitAddTorus.mFourierCoeff_const`: the zeroth coefficient is the integral, and a
  constant function has only its zeroth coefficient.
* `TauCeti.UnitAddTorus.hasSum_sq_mFourierCoeff_of_memLp`: Parseval's identity for a
  square-integrable function, and `MeasureTheory.MemLp.eLpNorm_mFourierCoeff_two_eq`, its form
  `‖f̂‖_{ℓ²(ℤᵈ)} = ‖f‖_{L²}` for the counting measure on `ℤᵈ`.
* `TauCeti.UnitAddTorus.mFourierCoeff_eq_zero_of_infinite`: by Parseval, a Fourier coefficient of a
  square-integrable function shared by infinitely many frequencies is zero.
* `TauCeti.UnitAddTorus.not_sum_mul_mFourier_ae_eq_const`: a trigonometric polynomial with a
  nonzero coefficient at a nonzero frequency is not almost everywhere constant.
* `TauCeti.UnitAddTorus.eNorm_mFourierCoeff_le_eLpNorm_one`,
  `TauCeti.UnitAddTorus.eLpNorm_mFourierCoeff_top_le`: `‖f̂‖_{ℓ^∞(ℤᵈ)} ≤ ‖f‖_{L¹}`.
* `TauCeti.UnitAddTorus.eLpNorm_sum_mFourier_smul_top_le`: a trigonometric polynomial is bounded
  by the `ℓ¹` norm of its coefficients.
-/

public section

open MeasureTheory UnitAddTorus
open scoped ENNReal

variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace UnitAddTorus

/-- The Fourier coefficients of a sum of integrable functions are the sums of their
coefficients. -/
theorem mFourierCoeff_add {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (n : d → ℤ) : mFourierCoeff (f + g) n = mFourierCoeff f n + mFourierCoeff g n := by
  have hφ (h : UnitAddTorus d → E) (hh : Integrable h) :
      Integrable (fun z ↦ mFourier (-n) z • h z) :=
    hh.bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ (norm_mFourier_apply _ z).le)
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.add_apply, smul_add]
  exact integral_add (hφ f hf) (hφ g hg)

/-- Fourier coefficients commute with finite sums of integrable functions. -/
theorem mFourierCoeff_sum {ι : Type*} {s : Finset ι} {f : ι → UnitAddTorus d → E}
    (hf : ∀ i ∈ s, Integrable (f i)) (n : d → ℤ) :
    mFourierCoeff (∑ i ∈ s, f i) n = ∑ i ∈ s, mFourierCoeff (f i) n := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Finset.sum_apply,
    Finset.smul_sum]
  exact integral_finsetSum _ fun i hi ↦
    (hf i hi).bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ (norm_mFourier_apply _ z).le)

/-- Taking Fourier coefficients commutes with scalar multiplication. -/
@[simp]
theorem mFourierCoeff_smul (c : ℂ) (f : UnitAddTorus d → E) (n : d → ℤ) :
    mFourierCoeff (c • f) n = c • mFourierCoeff f n := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.smul_apply, smul_comm _ c,
    integral_smul]

/-- The Fourier coefficients of a difference of integrable functions are the differences of their
coefficients. -/
theorem mFourierCoeff_sub {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (n : d → ℤ) : mFourierCoeff (f - g) n = mFourierCoeff f n - mFourierCoeff g n := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, mFourierCoeff_add hf (hg.smul (-1 : ℂ)),
    mFourierCoeff_smul, neg_one_smul, sub_eq_add_neg]

/-- The Fourier coefficients of the zero function vanish. -/
@[simp]
theorem mFourierCoeff_zero (n : d → ℤ) : mFourierCoeff (0 : UnitAddTorus d → E) n = 0 := by
  simpa using mFourierCoeff_smul (0 : ℂ) (0 : UnitAddTorus d → E) n

/-- A continuous linear map commutes with taking the Fourier coefficients of an integrable
function. -/
theorem _root_.ContinuousLinearMap.map_mFourierCoeff [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F)
    {f : UnitAddTorus d → E} (hf : Integrable f) (n : d → ℤ) :
    L (mFourierCoeff f n) = mFourierCoeff (fun t ↦ L (f t)) n := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← L.map_smul]
  exact (L.integral_comp_comm (hf.bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ (norm_mFourier_apply _ z).le))).symm

/-- Pairing the Fourier coefficients of an integrable `f` with finitely many vectors `c n` through a
continuous bilinear form `B` is integrating `B (f t)` against the trigonometric polynomial
`∑ₙ e₋ₙ • c n`. -/
theorem _root_.ContinuousLinearMap.finsupp_sum_apply_mFourierCoeff [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (B : E →L[ℂ] F →L[ℂ] ℂ) {f : UnitAddTorus d → E}
    (hf : Integrable f) (c : (d → ℤ) →₀ F) :
    (c.sum fun n y ↦ B (mFourierCoeff f n) y) =
      ∫ t, B (f t) (c.sum fun n y ↦ mFourier (-n) t • y) := by
  have hint (n : d → ℤ) : Integrable fun t ↦ mFourier (-n) t • B (f t) (c n) :=
    ((B.flip (c n)).integrable_comp hf).bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ (norm_mFourier_apply _ t).le)
  have hpt (t : UnitAddTorus d) : B (f t) (c.sum fun n y ↦ mFourier (-n) t • y) =
      ∑ n ∈ c.support, mFourier (-n) t • B (f t) (c n) := by
    simp [Finsupp.sum]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [← B.flip_apply, (B.flip (c n)).map_mFourierCoeff hf,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [ContinuousLinearMap.flip_apply]

end UnitAddTorus

namespace TauCeti.UnitAddTorus

variable [CompleteSpace E]

/-- The Fourier coefficients of the monomial `mFourier n` are those of the Kronecker delta at
`n`. -/
@[simp]
theorem mFourierCoeff_mFourier (n m : d → ℤ) :
    mFourierCoeff (mFourier n) m = (Pi.single n 1 : (d → ℤ) → ℂ) m := by
  have h : mFourierBasis.repr (mFourierBasis n) m = _ := mFourierBasis_repr _ m
  rw [HilbertBasis.repr_self, lp.single_apply, coe_mFourierBasis, mFourierCoeff_toLp] at h
  exact h.symm

/-- The Fourier coefficients of an absolutely convergent trigonometric series
`∑' n, mFourier n • c n` are its coefficients `c`. -/
theorem mFourierCoeff_tsum_mFourier_smul {c : (d → ℤ) → E} (hc : Summable fun n ↦ ‖c n‖)
    (m : d → ℤ) : mFourierCoeff (fun z ↦ ∑' n, mFourier n z • c n) m = c m := by
  classical
  have hint (n : d → ℤ) : Integrable fun z : UnitAddTorus d ↦ mFourier (-m) z •
      (mFourier n z • c n) :=
    (by fun_prop : Continuous fun z : UnitAddTorus d ↦ mFourier (-m) z •
      (mFourier n z • c n)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm (n : d → ℤ) : ∫ z, ‖mFourier (-m) z • (mFourier n z • c n)‖ = ‖c n‖ := by
    simp [norm_smul, norm_mFourier_apply, probReal_univ]
  have hsum (z : UnitAddTorus d) : Summable fun n ↦ mFourier n z • c n :=
    Summable.of_norm <| by simpa [norm_smul, norm_mFourier_apply] using hc
  have hcoeff (n : d → ℤ) : ∫ z, mFourier (-m) z • (mFourier n z • c n) =
      (Pi.single n 1 : (d → ℤ) → ℂ) m • c n := by
    rw [← mFourierCoeff_mFourier, mFourierCoeff_eq_integral_volume (mFourier n),
      ← integral_smul_const]
    simp_rw [smul_smul, smul_eq_mul]
  calc mFourierCoeff (fun z ↦ ∑' n, mFourier n z • c n) m
      = ∫ z, ∑' n, mFourier (-m) z • (mFourier n z • c n) := by
        rw [mFourierCoeff_eq_integral_volume]
        exact integral_congr_ae (.of_forall fun z ↦ ((hsum z).tsum_const_smul _).symm)
    _ = ∑' n, (Pi.single n 1 : (d → ℤ) → ℂ) m • c n := by
        rw [← integral_tsum_of_summable_integral_norm hint (by simpa only [hnorm] using hc)]
        simp only [hcoeff]
    _ = c m := by
        rw [tsum_eq_single m fun n hn ↦ by simp [Ne.symm hn]]
        simp

/-- The Fourier coefficients of an absolutely convergent scalar trigonometric series
`∑' n, c n • mFourier n` are its coefficients `c`. -/
theorem mFourierCoeff_tsum_smul_mFourier {c : (d → ℤ) → ℂ} (hc : Summable fun n ↦ ‖c n‖)
    (m : d → ℤ) : mFourierCoeff (fun z ↦ ∑' n, c n • mFourier n z) m = c m := by
  simp_rw [smul_eq_mul, mul_comm (c _)]
  simpa only [smul_eq_mul] using mFourierCoeff_tsum_mFourier_smul hc m

/-- The Fourier coefficients of a trigonometric polynomial `∑ n ∈ s, mFourier n • c n` are its
coefficients `c` on `s` and zero elsewhere. -/
@[simp]
theorem mFourierCoeff_sum_mFourier_smul (s : Finset (d → ℤ)) (c : (d → ℤ) → E) (m : d → ℤ) :
    mFourierCoeff (fun x ↦ ∑ n ∈ s, mFourier n x • c n) m = if m ∈ s then c m else 0 := by
  classical
  have h := mFourierCoeff_tsum_mFourier_smul (c := fun n ↦ if n ∈ s then c n else 0)
    (summable_of_ne_finset_zero (s := s) fun n hn ↦ by simp [hn]) m
  have hs (x : UnitAddTorus d) : ∑' n, (if n ∈ s then mFourier n x • c n else 0) =
      ∑ n ∈ s, mFourier n x • c n := by
    rw [tsum_eq_sum (s := s) fun n hn ↦ by simp [hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  simpa only [smul_ite, smul_zero, hs] using h

/-- The Fourier coefficients of a scalar trigonometric polynomial `∑ n ∈ s, mFourier n * c n`, the
`simp` normal form of `mFourierCoeff_sum_mFourier_smul` for `E = ℂ`. -/
@[simp]
theorem mFourierCoeff_sum_mFourier_mul (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (m : d → ℤ) :
    mFourierCoeff (fun x ↦ ∑ n ∈ s, mFourier n x * c n) m = if m ∈ s then c m else 0 := by
  simpa only [smul_eq_mul] using mFourierCoeff_sum_mFourier_smul s c m

/-- The Fourier coefficients of a scalar trigonometric polynomial `∑ n ∈ s, c n * mFourier n` are
its coefficients `c` on `s` and zero elsewhere. -/
@[simp]
theorem mFourierCoeff_sum_mul_mFourier (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (m : d → ℤ) :
    mFourierCoeff (fun x ↦ ∑ n ∈ s, c n * mFourier n x) m = if m ∈ s then c m else 0 := by
  simp_rw [mul_comm (c _)]
  exact mFourierCoeff_sum_mFourier_mul s c m

/-- **Fourier coefficients of a product.** If `g` is continuous on the torus with summable Fourier
coefficients and `f` is integrable, the Fourier coefficients of `g f` are the convolution of those
of `g` and `f`, the series converging absolutely: `(g f)^(n) = ∑ₘ ĝ(m) f̂(n - m)`. -/
theorem hasSum_mFourierCoeff_mul {g : C(UnitAddTorus d, ℂ)} (hg : Summable (mFourierCoeff g))
    {f : UnitAddTorus d → ℂ} (hf : Integrable f) (n : d → ℤ) :
    HasSum (fun m ↦ mFourierCoeff g m * mFourierCoeff f (n - m))
      (mFourierCoeff (fun x ↦ g x * f x) n) := by
  -- Expanding `g` in its Fourier series, the integrand of `(g f)^(n)` is the sum of the
  -- `F m = ĝ(m) e_{m - n} f`, whose integrals are `ĝ(m) f̂(n - m)`.
  set F : (d → ℤ) → UnitAddTorus d → ℂ := fun m x ↦
    mFourierCoeff g m * (mFourier (-(n - m)) x * f x)
  have hF_int (m : d → ℤ) : Integrable (F m) :=
    (hf.bdd_mul (mFourier (-(n - m))).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ (norm_mFourier_apply _ x).le)).const_mul _
  have hF_norm (m : d → ℤ) : ∫ x, ‖F m x‖ = ‖mFourierCoeff g m‖ * ∫ x, ‖f x‖ := by
    simp only [F, norm_mul, norm_mFourier_apply, one_mul]
    exact integral_const_mul _ _
  have hF : HasSum (fun m ↦ ∫ x, F m x) (∫ x, ∑' m, F m x) :=
    hasSum_integral_of_summable_integral_norm hF_int
      (by simpa only [hF_norm] using hg.norm.mul_right (∫ x, ‖f x‖))
  have hF_eq (m : d → ℤ) : ∫ x, F m x = mFourierCoeff g m * mFourierCoeff f (n - m) := by
    rw [integral_const_mul, mFourierCoeff_eq_integral_volume f]
    simp only [smul_eq_mul]
  have hsum (x : UnitAddTorus d) : ∑' m, F m x = mFourier (-n) x • (g x * f x) := by
    have hx : HasSum (fun m ↦ mFourierCoeff g m * mFourier m x) (g x) := by
      simpa only [smul_eq_mul] using hasSum_mFourier_series_apply_of_summable hg x
    refine (HasSum.tsum_eq ?_)
    convert hx.mul_right (mFourier (-n) x * f x) using 1
    · funext m
      simp only [F, show -(n - m) = m + -n by abel, mFourier_add]
      ring
    · rw [smul_eq_mul]
      ring
  simpa only [hF_eq, hsum, mFourierCoeff_eq_integral_volume] using hF

/-! ### Fourier coefficients of `Lᵖ` functions -/

section Lp

-- Mathlib's monomials `mFourierLp` and Fourier basis `mFourierBasis` live on `Lᵖ` for the
-- product of the Haar probability measures on the circle factors, the volume this scope gives;
-- state the results on that same space. The scope also records that the volume on each circle
-- factor is a probability measure, without which the Fourier coefficients are not bounded by the
-- `Lᵖ` norms, `1 ≤ p`, below.
open scoped TauCeti.UnitAddTorus.Haar

/-- The volume of the torus, for the measure given by `instMeasureSpaceUnitAddCircle` on each
circle factor, is a probability measure. That volume is by definition the product
`Measure.pi fun _ ↦ AddCircle.haarAddCircle` of the Haar probability measures, so the instance is
the one Mathlib provides for that product. -/
theorem isProbabilityMeasure_volume : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ ↦ AddCircle.haarAddCircle))

/-- Every Fourier coefficient of `f ∈ Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`, is bounded by the `Lᵖ` norm of `f`: it
is bounded by the `L¹` norm, and `𝕋ᵈ` has measure one. -/
theorem norm_mFourierCoeff_le_norm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    ‖mFourierCoeff f n‖ ≤ ‖f‖ := by
  have h1 : ‖mFourierCoeff f n‖ ≤ (eLpNorm f 1 volume).toReal := by
    refine (norm_integral_le_lintegral_norm _).trans_eq ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    simp only [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul, ofReal_norm]
  refine h1.trans ?_
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)

omit [CompleteSpace E] in
/-- The Fourier coefficients of a function on the torus only depend on its almost-everywhere
class for the product of the Haar probability measures on the circle factors. -/
theorem mFourierCoeff_congr_ae {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) :
    mFourierCoeff f = mFourierCoeff g :=
  funext fun _ ↦ integral_congr_ae <| .smul (.refl _ _) h

/-- The `n`-th Fourier coefficient on `Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`, as a continuous linear functional. -/
noncomputable def mFourierCoeffCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : d → ℤ) :
    Lp ℂ p (volume : Measure (UnitAddTorus d)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := mFourierCoeff f n
      map_add' f g := by
        -- `mFourierCoeff_add` asks for integrability for the volume of the torus, which is the
        -- product of the Haar measures used here.
        rw [mFourierCoeff_congr_ae (Lp.coeFn_add f g), mFourierCoeff_add
          (by rw [volume_eq_pi_haarAddCircle]; exact (Lp.memLp f).integrable Fact.out)
          (by rw [volume_eq_pi_haarAddCircle]; exact (Lp.memLp g).integrable Fact.out)]
      map_smul' c f := by
        rw [mFourierCoeff_congr_ae (Lp.coeFn_smul c f), mFourierCoeff_smul, RingHom.id_apply,
          smul_eq_mul] }
    1 fun f ↦ by simpa using norm_mFourierCoeff_le_norm f n

@[simp]
theorem mFourierCoeffCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    mFourierCoeffCLM p n f = mFourierCoeff f n := (rfl)

/-- The Fourier coefficients of functions in `Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`, as a linear map to the formal
Fourier series `ℤᵈ → ℂ`. -/
noncomputable def mFourierCoeffLpₗ (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure (UnitAddTorus d)) →ₗ[ℂ] (d → ℤ) → ℂ :=
  LinearMap.pi fun n ↦ (mFourierCoeffCLM p n).toLinearMap

@[simp]
theorem mFourierCoeffLpₗ_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) : mFourierCoeffLpₗ p f = mFourierCoeff f :=
  (rfl)

/-- The `n`-th Fourier coefficient of a continuous function on the torus, as a continuous linear
functional for the supremum norm. -/
noncomputable def mFourierCoeffContinuousMapCLM (n : d → ℤ) : C(UnitAddTorus d, ℂ) →L[ℂ] ℂ :=
  (mFourierCoeffCLM ∞ n).comp (ContinuousMap.toLp (E := ℂ) ∞ volume ℂ)

@[simp]
theorem mFourierCoeffContinuousMapCLM_apply (n : d → ℤ) (f : C(UnitAddTorus d, ℂ)) :
    mFourierCoeffContinuousMapCLM n f = mFourierCoeff f n := by
  rw [mFourierCoeffContinuousMapCLM, ContinuousLinearMap.comp_apply, mFourierCoeffCLM_apply,
    mFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp volume f)]

/-- The Fourier coefficients of a continuous function on the torus are bounded by its supremum
norm. -/
theorem norm_mFourierCoeffContinuousMapCLM_le (n : d → ℤ) :
    ‖mFourierCoeffContinuousMapCLM (d := d) n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [mFourierCoeffContinuousMapCLM, ContinuousLinearMap.comp_apply, mFourierCoeffCLM_apply,
      one_mul]
    exact (norm_mFourierCoeff_le_norm _ n).trans (ContinuousMap.norm_toLp_top_le volume f)

/-! ### Trigonometric polynomials in `Lᵖ` -/

/-- A trigonometric polynomial `∑ n ∈ s, a n • eₙ` in `Lᵖ(𝕋ᵈ)` agrees almost everywhere with the
function `x ↦ ∑ n ∈ s, a n eₙ(x)`. -/
theorem coeFn_sum_smul_mFourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset (d → ℤ))
    (a : (d → ℤ) → ℂ) :
    (∑ n ∈ s, a n • mFourierLp p n : Lp ℂ p (volume : Measure (UnitAddTorus d))) =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, a n * mFourier n x := by
  have h : ∀ n ∈ s, ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)),
      (a n • mFourierLp p n : Lp ℂ p (volume : Measure (UnitAddTorus d))) x =
        a n * mFourier n x := fun n _ ↦ by
    filter_upwards [Lp.coeFn_smul (a n) (mFourierLp p n), coeFn_mFourierLp p n] with x hx hx'
    rw [hx, Pi.smul_apply, hx', smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum s fun n ↦ a n • mFourierLp p n,
    (Filter.eventually_all_finset s).2 h] with x hx hx'
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl hx'

omit [CompleteSpace E] in
/-- **Vector-valued trigonometric polynomials.** Every element of the span of the classes
`t ↦ eₙ(t) x`, for `n ∈ ℤᵈ` and `x ∈ E`, in `Lᵖ(𝕋ᵈ; E)` is the class of a trigonometric polynomial
`t ↦ ∑ₙ eₙ(t) c n` with finitely supported coefficients `c : ℤᵈ →₀ E`. The measure is written as
the product of the Haar measures, as in Mathlib's `mFourierLp`. -/
theorem exists_ae_eq_finsupp_sum_mFourier_smul_of_mem_span {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : Lp E p (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle)}
    (hg : g ∈ Submodule.span ℂ {f | ∃ φ ∈ Set.range (mFourierLp p), ∃ x : E,
      (ContinuousLinearMap.toSpanSingleton ℂ x).compLp φ = f}) :
    ∃ c : (d → ℤ) →₀ E, g =ᵐ[Measure.pi fun _ ↦ AddCircle.haarAddCircle]
      fun t ↦ c.sum fun n x ↦ mFourier n t • x := by
  -- The synthesis map `c ↦ ∑ₙ eₙ ⊗ c n`, whose range contains the generators.
  let S : ((d → ℤ) →₀ E) →ₗ[ℂ] Lp E p (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle) :=
    Finsupp.lsum ℂ fun n ↦ (Lp.tensorToLp ℂ E p _).comp (TensorProduct.mk ℂ _ E (mFourierLp p n))
  have hS (c : (d → ℤ) →₀ E) : S c =
      ∑ n ∈ c.support, (ContinuousLinearMap.toSpanSingleton ℂ (c n)).compLp (mFourierLp p n) := by
    simp [S, Finsupp.sum]
  obtain ⟨c, rfl⟩ : g ∈ LinearMap.range S := by
    refine Submodule.span_le.2 ?_ hg
    rintro _ ⟨_, ⟨n, rfl⟩, x, rfl⟩
    exact ⟨Finsupp.single n x, by simp [S]⟩
  refine ⟨c, ?_⟩
  filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp c.support (mFourierLp p) c,
    ae_all_iff.2 fun n ↦ coeFn_mFourierLp p n] with t h₁ h₂
  rw [hS, h₁, Finsupp.sum]
  simp only [h₂]

/-- The Fourier coefficients of a trigonometric polynomial `∑ n ∈ s, a n • eₙ` in `Lᵖ(𝕋ᵈ)` are `a`
on `s` and zero elsewhere. -/
theorem mFourierCoeff_sum_smul_mFourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset (d → ℤ))
    (a : (d → ℤ) → ℂ) (n : d → ℤ) :
    mFourierCoeff (∑ k ∈ s, a k • mFourierLp p k : Lp ℂ p (volume : Measure (UnitAddTorus d))) n =
      if n ∈ s then a n else 0 := by
  rw [mFourierCoeff_congr_ae (coeFn_sum_smul_mFourierLp p s a)]
  exact mFourierCoeff_sum_mul_mFourier s a n

/-- **Modulation preserves `Lᵖ` norms.** Multiplying a trigonometric polynomial by the monomial
`eₘ`, which shifts its frequencies by `m`, does not change its `Lᵖ` norm, since `|eₘ| = 1`. -/
theorem norm_sum_smul_mFourierLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset (d → ℤ))
    (a : (d → ℤ) → ℂ) (m : d → ℤ) :
    ‖(∑ n ∈ s, a n • mFourierLp p (n + m) : Lp ℂ p (volume : Measure (UnitAddTorus d)))‖ =
      ‖(∑ n ∈ s, a n • mFourierLp p n : Lp ℂ p (volume : Measure (UnitAddTorus d)))‖ := by
  -- Reindexed by its frequencies, the shifted polynomial is `eₘ` times the original one.
  have hre : (∑ n ∈ s, a n • mFourierLp p (n + m) : Lp ℂ p (volume : Measure (UnitAddTorus d))) =
      ∑ n ∈ s.map (addRightEmbedding m), a (n - m) • mFourierLp p n := by
    simp [Finset.sum_map]
  rw [hre, Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal
    (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [coeFn_sum_smul_mFourierLp p (s.map (addRightEmbedding m)) fun n ↦ a (n - m),
    coeFn_sum_smul_mFourierLp p s a] with x hx hx'
  rw [hx, hx', Finset.sum_map]
  simp only [addRightEmbedding_apply, add_sub_cancel_right, mFourier_add, ← mul_assoc,
    ← Finset.sum_mul, norm_mul, norm_mFourier_apply, mul_one]

/-- Every monomial `eₙ` has norm `1` in `Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`: it has modulus `1`, and the torus
has measure one. -/
@[simp]
theorem norm_mFourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : d → ℤ) :
    ‖(mFourierLp p n : Lp ℂ p (volume : Measure (UnitAddTorus d)))‖ = 1 := by
  have h : eLpNorm (mFourierLp p n : Lp ℂ p (volume : Measure (UnitAddTorus d))) p volume =
      eLpNorm (fun _ : UnitAddTorus d ↦ (1 : ℂ)) p volume :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) aestronglyMeasurable_const (by
      filter_upwards [coeFn_mFourierLp p n] with x hx
      rw [hx, norm_mFourier_apply, norm_one])
  have := isProbabilityMeasure_volume (d := d)
  rw [Lp.norm_def, h, eLpNorm_const _ (zero_lt_one.trans_le Fact.out).ne' (NeZero.ne _)]
  simp

/-- The monomial `e₀` is the constant function `1`, the indicator of the whole torus, in
`Lᵖ(𝕋ᵈ)`. -/
theorem mFourierLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (mFourierLp p 0 : Lp ℂ p (volume : Measure (UnitAddTorus d))) =
      indicatorConstLp p MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ) := by
  refine Lp.ext ?_
  -- Under the instance `instMeasureSpaceUnitAddCircle` of the open scope, the volume of the torus
  -- is by definition `Measure.pi fun _ ↦ AddCircle.haarAddCircle`, the measure for which
  -- `coeFn_mFourierLp` holds, so both almost-everywhere statements concern the same measure.
  filter_upwards [coeFn_mFourierLp p 0, indicatorConstLp_coeFn (p := p) (c := (1 : ℂ))]
    with x h₁ h₂
  rw [h₁, h₂, mFourier_zero, Set.indicator_univ, one_apply]

/-! ### Multipliers with finitely supported real symbols -/

section FiniteSymbol

open scoped InnerProductSpace

variable {m : (d → ℤ) → ℝ}

/-- Multiplying a formal Fourier series `c` by a real symbol `m` that vanishes off a finite set `s`
gives the trigonometric polynomial `∑ₙ m(n) c(n) eₙ = ∑_{n ∈ s} m(n) c(n) eₙ`. -/
theorem tsum_ofReal_mul_mul_mFourier_eq_sum {s : Finset (d → ℤ)} (hs : ∀ n ∉ s, m n = 0)
    (c : (d → ℤ) → ℂ) (z : UnitAddTorus d) :
    ∑' n, (m n : ℂ) * c n * mFourier n z = ∑ n ∈ s, (m n : ℂ) * c n * mFourier n z :=
  tsum_eq_sum fun n hn ↦ by simp [hs n hn]

/-- A scalar trigonometric series `∑ₙ b(n) eₙ` is continuous, with no assumption on `b`: since
`|b(n) eₙ(z)| = |b(n)|`, it converges absolutely and uniformly when `b` is absolutely summable, and
otherwise its sum is `0` at every point. -/
theorem continuous_tsum_mul_mFourier (b : (d → ℤ) → ℂ) :
    Continuous fun z ↦ ∑' n, b n * mFourier n z := by
  by_cases hb : Summable fun n ↦ ‖b n‖
  · exact continuous_tsum (fun n ↦ by fun_prop) hb fun n z ↦ by simp [norm_mFourier_apply]
  · have hz (z : UnitAddTorus d) : ¬ Summable fun n ↦ b n * mFourier n z := fun hs ↦
      hb (by simpa [norm_mFourier_apply] using summable_norm_iff.2 hs)
    exact (continuous_const (y := (0 : ℂ))).congr fun z ↦ (tsum_eq_zero_of_not_summable (hz z)).symm

/-- A scalar trigonometric series `∑ₙ b(n) eₙ` lies in every `Lᵖ(𝕋ᵈ)`, with no assumption on `b`:
it is continuous (`TauCeti.UnitAddTorus.continuous_tsum_mul_mFourier`). -/
theorem memLp_tsum_mul_mFourier (b : (d → ℤ) → ℂ) (p : ℝ≥0∞) :
    MemLp (fun z ↦ ∑' n, b n * mFourier n z) p volume :=
  (continuous_tsum_mul_mFourier b).memLp_of_hasCompactSupport (.of_compactSpace _)

variable (hm : (Function.support m).Finite)
include hm

/-- The Fourier coefficients of `∑ₙ m(n) c(n) eₙ`, for a finitely supported real symbol `m`, are
`m(n) c(n)`. -/
theorem mFourierCoeff_tsum_ofReal_mul_mul_mFourier (c : (d → ℤ) → ℂ) :
    mFourierCoeff (fun z ↦ ∑' n, (m n : ℂ) * c n * mFourier n z) =
      fun n ↦ (m n : ℂ) * c n := by
  have hs : ∀ n ∉ hm.toFinset, m n = 0 := by simp
  funext n
  simp only [tsum_ofReal_mul_mul_mFourier_eq_sum hs, mFourierCoeff_sum_mul_mFourier]
  split_ifs with hn
  · rfl
  · simp [hs n hn]

/-- For a finitely supported real symbol `m`, the series `∑ₙ m(n) c(n) • eₙ` in `Lᵖ(𝕋ᵈ)` agrees
almost everywhere with the function `z ↦ ∑ₙ m(n) c(n) eₙ(z)`. -/
theorem coeFn_tsum_ofReal_mul_smul_mFourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ) :
    (∑' n, ((m n : ℂ) * c n) • mFourierLp p n : Lp ℂ p (volume : Measure (UnitAddTorus d)))
      =ᵐ[volume] fun z ↦ ∑' n, (m n : ℂ) * c n * mFourier n z := by
  have hs : ∀ n ∉ hm.toFinset, m n = 0 := by simp
  simp only [tsum_ofReal_mul_mul_mFourier_eq_sum hs]
  rw [tsum_eq_sum (s := hm.toFinset) fun n hn ↦ by simp [hs n hn]]
  exact coeFn_sum_smul_mFourierLp p hm.toFinset _

/-- Pairing the trigonometric polynomial `∑ₙ m(n) c(n) eₙ` of a finitely supported real symbol `m`
with an integrable `g` gives `∑ₙ m(n) conj (c(n)) ĝ(n)`. -/
theorem integral_inner_tsum_ofReal_mul_mul_mFourier {g : UnitAddTorus d → ℂ}
    (hg : Integrable g volume) (c : (d → ℤ) → ℂ) :
    ∫ z, ⟪∑' n, (m n : ℂ) * c n * mFourier n z, g z⟫_ℂ =
      ∑' n, (m n : ℂ) * (starRingEnd ℂ (c n) * mFourierCoeff g n) := by
  set s := hm.toFinset
  have hs : ∀ n ∉ s, m n = 0 := by simp [s]
  have hint (n : d → ℤ) : Integrable (fun z ↦ mFourier (-n) z * g z) volume :=
    hg.bdd_mul (c := 1) (mFourier (-n)).continuous.aestronglyMeasurable
      (.of_forall fun z ↦ (norm_mFourier_apply (-n) z).le)
  rw [tsum_eq_sum (s := s) fun n hn ↦ by simp [hs n hn]]
  have h (z : UnitAddTorus d) : ⟪∑' n, (m n : ℂ) * c n * mFourier n z, g z⟫_ℂ = ∑ n ∈ s,
      ((m n : ℂ) * starRingEnd ℂ (c n)) * (mFourier (-n) z * g z) := by
    rw [tsum_ofReal_mul_mul_mFourier_eq_sum hs, RCLike.inner_apply', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, mFourier_neg]
    ring
  simp only [h]
  rw [integral_finsetSum _ fun n _ ↦ (hint n).const_mul _]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, mFourierCoeff, mul_assoc]
  simp only [smul_eq_mul]

/-- **Multipliers with a real symbol are symmetric.** For a finitely supported real symbol `m` and
integrable `f` and `g`, with `m(D) f = ∑ₙ m(n) f̂(n) eₙ`, `∫ ⟪m(D) f, g⟫ = ∫ ⟪f, m(D) g⟫`. -/
theorem integral_inner_tsum_ofReal_mul_mFourierCoeff_mul_mFourier_comm {f g : UnitAddTorus d → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ z, ⟪∑' n, (m n : ℂ) * mFourierCoeff f n * mFourier n z, g z⟫_ℂ =
      ∫ z, ⟪f z, ∑' n, (m n : ℂ) * mFourierCoeff g n * mFourier n z⟫_ℂ := by
  have h : ∫ z, ⟪f z, ∑' n, (m n : ℂ) * mFourierCoeff g n * mFourier n z⟫_ℂ =
      starRingEnd ℂ (∫ z, ⟪∑' n, (m n : ℂ) * mFourierCoeff g n * mFourier n z, f z⟫_ℂ) := by
    rw [← integral_conj]
    simp only [inner_conj_symm]
  rw [h, integral_inner_tsum_ofReal_mul_mul_mFourier hm hg,
    integral_inner_tsum_ofReal_mul_mul_mFourier hm hf, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

end FiniteSymbol

end Lp

omit [CompleteSpace E] in
/-- The zeroth Fourier coefficient of a function is its integral for the Haar probability. -/
theorem mFourierCoeff_zero_eq_integral (f : UnitAddTorus d → E) :
    mFourierCoeff f 0 = ∫ x, f x := by
  simp [mFourierCoeff_eq_integral_volume, mFourier_zero]

/-- The Fourier coefficients of a constant function `c` are `c` at `0` and zero elsewhere. -/
@[simp]
theorem mFourierCoeff_const (c : E) :
    mFourierCoeff (fun _ : UnitAddTorus d ↦ c) = Pi.single 0 c := by
  ext n
  simpa [mFourier_zero, Pi.single_apply] using mFourierCoeff_sum_mFourier_smul {0} (fun _ ↦ c) n

/-- **Parseval for square-integrable functions.** The squared norms of the Fourier coefficients
of a square-integrable function `f` on the torus sum to `∫ ‖f‖²`. -/
theorem hasSum_sq_mFourierCoeff_of_memLp {f : UnitAddTorus d → ℂ} (hf : MemLp f 2 volume) :
    HasSum (fun n ↦ ‖mFourierCoeff f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by
  rw [volume_eq_pi_haarAddCircle] at hf ⊢
  have h := hasSum_sq_mFourierCoeff (d := d) (hf.toLp f)
  rw [mFourierCoeff_congr_ae hf.coeFn_toLp] at h
  convert h using 1
  exact integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])

/-- **Parseval's identity** for the `L²` seminorms: the Fourier coefficients of a square-integrable
function on the torus have `‖f̂‖_{ℓ²(ℤᵈ)} = ‖f‖_{L²}`, where `ℓ²(ℤᵈ)` carries the counting
measure. -/
theorem _root_.MeasureTheory.MemLp.eLpNorm_mFourierCoeff_two_eq {f : UnitAddTorus d → ℂ}
    (hf : MemLp f 2 volume) :
    eLpNorm (mFourierCoeff f) 2 Measure.count = eLpNorm f 2 volume := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  rw [volume_eq_pi_haarAddCircle] at hf ⊢
  rw [← mFourierCoeff_congr_ae hf.coeFn_toLp, ← eLpNorm_congr_ae hf.coeFn_toLp,
    ← funext (mFourierBasis_repr (hf.toLp f)), lp.eLpNorm_count, LinearIsometryEquiv.eNorm_map,
    Lp.eNorm_def]
  -- Mathlib's `L²(UnitAddTorus d)` is built with its file-local volume on the circle, the Haar
  -- probability measure, so its volume is this product measure by definition.
  rfl

/-- **Square-summable Fourier coefficients vanish on infinite level sets.** If `f` is square
integrable on the torus and its Fourier coefficient at `n` is also its coefficient at every
frequency of an infinite set `S`, that coefficient is zero. -/
theorem mFourierCoeff_eq_zero_of_infinite {f : UnitAddTorus d → ℂ} (hf : MemLp f 2 volume)
    {S : Set (d → ℤ)} (hS : S.Infinite) {n : d → ℤ}
    (h : ∀ m ∈ S, mFourierCoeff f m = mFourierCoeff f n) : mFourierCoeff f n = 0 := by
  by_contra hc
  have hfin := (hasSum_sq_mFourierCoeff_of_memLp hf).summable.tendsto_cofinite_zero
    |>.eventually (gt_mem_nhds (pow_pos (norm_pos_iff.2 hc) 2))
  rw [Filter.eventually_cofinite] at hfin
  exact hS (hfin.subset fun m hm ↦ by simp [h m hm])

/-- **Trigonometric polynomials with a nonzero frequency are not constant.** A trigonometric
polynomial `∑ m ∈ O, a m * eₘ` whose coefficient `a n` at a frequency `n ≠ 0` is nonzero is not
almost everywhere equal to a constant. -/
theorem not_sum_mul_mFourier_ae_eq_const {O : Finset (d → ℤ)} {a : (d → ℤ) → ℂ} {n : d → ℤ}
    (hn : n ≠ 0) (hnO : n ∈ O) (ha : a n ≠ 0) (c : ℂ) :
    ¬ (fun x ↦ ∑ m ∈ O, a m * mFourier m x) =ᵐ[volume] fun _ ↦ c := by
  intro hc
  rw [volume_eq_pi_haarAddCircle] at hc
  have h := congrFun (mFourierCoeff_congr_ae hc) n
  simp only [mFourierCoeff_sum_mul_mFourier, mFourierCoeff_const, Pi.single_eq_of_ne hn, hnO,
    ↓reduceIte] at h
  exact ha h

omit [CompleteSpace E] in
/-- Every Fourier coefficient of a function on the torus is bounded by its `L¹` norm. -/
theorem eNorm_mFourierCoeff_le_eLpNorm_one (f : UnitAddTorus d → E) (n : d → ℤ) :
    ‖mFourierCoeff f n‖ₑ ≤ eLpNorm f 1 volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · rw [mFourierCoeff_eq_integral_volume, eLpNorm_one_eq_lintegral_eNorm hf]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z ↦ ?_)
    rw [eNorm_smul, ← ofReal_norm (mFourier (-n) z), norm_mFourier_apply,
      ENNReal.ofReal_one, one_mul]
  · simp [eLpNorm, hf]

omit [CompleteSpace E] in
/-- **The `ℓ^∞` bound for Fourier coefficients**: `‖f̂‖_{ℓ^∞(ℤᵈ)} ≤ ‖f‖_{L¹}` on the torus. -/
theorem eLpNorm_mFourierCoeff_top_le (f : UnitAddTorus d → E) :
    eLpNorm (mFourierCoeff f) ∞ Measure.count ≤ eLpNorm f 1 volume := by
  rw [eLpNorm_count_top]
  exact iSup_le (eNorm_mFourierCoeff_le_eLpNorm_one f)

omit [CompleteSpace E] in
/-- A trigonometric polynomial on the torus is bounded by the `ℓ¹` norm of its coefficients:
`‖∑_{n ∈ s} c n eₙ‖_{L^∞} ≤ ‖c‖_{ℓ¹(ℤᵈ)}`. -/
theorem eLpNorm_sum_mFourier_smul_top_le (s : Finset (d → ℤ)) (c : (d → ℤ) → E) :
    eLpNorm (fun x : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n x • c n) ∞ volume ≤
      eLpNorm c 1 Measure.count := by
  have hc : Continuous fun x : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n x • c n := by fun_prop
  rw [eLpNorm_exponent_top hc.aestronglyMeasurable,
    eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_le_tsum s))
  rw [eNorm_smul, ← ofReal_norm (mFourier n x), norm_mFourier_apply,
    ENNReal.ofReal_one, one_mul]

end TauCeti.UnitAddTorus
