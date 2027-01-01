/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.Dilation
public import TauCeti.Analysis.Sobolev.Wkp.Algebra
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# Semiclassical Sobolev norms on the whole space

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let `h > 0` be a
length scale. The **semiclassical Sobolev norm** of order `k` of a function `f` on `E` measures
its derivatives in units of `h`, against the volume normalized by `h⁻ⁿ`:

`‖f‖_{k,h} = h^(-n/2) ∑_{i ≤ k} hⁱ ‖Dⁱ f‖₂`

(`TauCeti.semiclassicalSobolevNorm`). At `h = 1` it is the sum of the `L²` norms of the
derivatives through order `k` (`TauCeti.semiclassicalSobolevNorm_one`), and for `f` of class `Cᵏ`
and every `h > 0` it is that sum for the dilated function `f (h • ·)`
(`TauCeti.semiclassicalSobolevNorm_eq_comp_smul`): the norm reads `f` in coordinates in which the
scale `h` has unit size. It is invariant under translations
(`TauCeti.semiclassicalSobolevNorm_comp_sub`), so a fixed profile `g` placed at scale `h` about
any centre `x` has the unit-scale norm of `g`, `‖g (h⁻¹ • (· - x))‖_{k,h} = ‖g‖_{k,1}`
(`TauCeti.semiclassicalSobolevNorm_comp_inv_smul_sub`). The weights are those of the natural
norms of fields concentrating at scale `h`, such as the rescaled Seiberg–Witten fields of Taubes's
large-parameter analysis, whose profiles vary on the scale `h = (2r)^(-1/2)` and whose deviation
from the vacuum lives in tubes of volume comparable to `h²`.

Since the dilation commutes with products and does not change sup norms, the two basic estimates
of the unscaled norm, the Sobolev embedding and the algebra property for `2k > n`
(`TauCeti.exists_norm_le_mul_sum_lpNorm_iteratedFDeriv`,
`TauCeti.exists_sum_lpNorm_iteratedFDeriv_mul_le`), hold for the semiclassical norms **with
constants independent of `h`**:

* `‖f(x)‖ ≤ C ‖f‖_{k,h}` (`TauCeti.exists_norm_le_mul_semiclassicalSobolevNorm`), for functions
  with values in any real normed space;
* `‖f g‖_{k,h} ≤ C ‖f‖_{k,h} ‖g‖_{k,h}` (`TauCeti.exists_semiclassicalSobolevNorm_mul_le`).

The algebra estimate extends to every continuous bilinear map `L` with finite-dimensional source
spaces, `‖L (f, g)‖_{k,h} ≤ C ‖L‖ ‖f‖_{k,h} ‖g‖_{k,h}` with `C` independent of `h` and `L`
(`TauCeti.exists_semiclassicalSobolevNorm_bilinear_le`), by expanding `f` and `g` in bases of the
two sources into finitely many products of scalar coordinates and composing with fixed linear
maps, which does not increase the norm by more than their operator norm
(`TauCeti.semiclassicalSobolevNorm_clm_comp_le`). This covers the nonlinear terms of field
equations, such as Clifford multiplication of a spinor by a one-form.

These give pointwise control of nonlinear terms at the microscopic scale without any loss in `h`.
The unscaled norms behave quite differently: on a function concentrated at scale `h`, the sum of
the unscaled `L²` norms of the derivatives through order `k > n / 2` grows like `h^(n/2 - k)`
relative to its sup norm.

**Multipliers.** Multiplication by a scalar function `g` whose derivatives obey the semiclassical
bounds `hⁱ ‖Dⁱ g‖ ≤ B` for `i ≤ k`, such as a gauge transformation or a cutoff varying on the scale
`h`, is bounded on the semiclassical norms, with a constant depending only on `k` and `B`:
`‖g • f‖_{k,h} ≤ (k + 1) 2ᵏ B ‖f‖_{k,h}`
(`TauCeti.semiclassicalSobolevNorm_smul_le_of_le_left`). The same bound holds with the roles
reversed, for a vector-valued `f` with these bounds and a square-integrable scalar `g`
(`TauCeti.semiclassicalSobolevNorm_smul_le_of_le_right`). Both follow from the Leibniz rule, in
which each derivative is weighted by the power of `h` matching its order
(`ContDiff.pow_mul_norm_iteratedFDeriv_smul_le_of_le_left`,
`ContDiff.pow_mul_norm_iteratedFDeriv_smul_le_of_le_right`). Unlike the algebra estimate they need
no Sobolev embedding, so they hold for every order `k` and in every dimension.

When the support of the multiplier `g` of the first bound lies in a set `s`, only the derivatives
of `f` on `s` enter: `‖g • f‖_{k,h} ≤ (k + 1) 2ᵏ B ‖f‖_{k,h,s}`
(`TauCeti.semiclassicalSobolevNorm_smul_le_of_le_left_of_tsupport_subset`). Here `‖·‖_{k,h,s}` is
the semiclassical norm over the set `s`, with the `L²` norms of the derivatives taken over `s`
(`TauCeti.semiclassicalSobolevNormOn`). When `Dⁱ f` is square integrable for `i ≤ k`, the norm of
`f` over the complement of the ball of radius `r` about a point tends to zero as `r → ∞`
(`TauCeti.tendsto_semiclassicalSobolevNormOn_compl_ball`).

The bound `‖g • f‖_{k,h} ≤ (k + 1) 2ᵏ B ‖f‖_{k,h}` also holds for an operator-valued multiplier
`A : E → F →L[ℝ] G`, such as a change of frame of a vector bundle, acting by `y ↦ A y (f y)`
(`TauCeti.semiclassicalSobolevNorm_clm_apply_le_of_le_left`, from
`ContDiff.pow_mul_norm_iteratedFDeriv_clm_apply_le_of_le_left`).

**Square sums.** The norm is a sum of the scaled `L²` norms `hⁱ ‖Dⁱ f‖₂`; the Hilbert-type
square sum `∑_{i ≤ k} (hⁱ ‖Dⁱ f‖₂)²` lies between `hⁿ ‖f‖_{k,h}² / (k + 1)` and `hⁿ ‖f‖_{k,h}²`
(`TauCeti.sum_sq_le_rpow_mul_semiclassicalSobolevNorm_sq`,
`TauCeti.rpow_mul_semiclassicalSobolevNorm_sq_le`), so every bound
`‖φ‖_{k,h} ≤ C ‖u‖_{k,h}` gives one between square sums with the constant `(k + 1) C²`
(`TauCeti.sum_sq_le_mul_sum_sq_of_semiclassicalSobolevNorm_le`).

**The scaled jet.** For `h > 0` and `f` with square-integrable derivatives through order `k`, the
squared norm is comparable, with constant `k + 1` in both directions, to
`h⁻ⁿ ∫ (∑_{i ≤ k} hⁱ ‖Dⁱ f (y)‖)² dy`, the integral of the square of the pointwise scaled jet
(`TauCeti.sq_semiclassicalSobolevNorm_le_integral`,
`TauCeti.integral_le_sq_semiclassicalSobolevNorm`), so pointwise estimates of the scaled jet
integrate to estimates of the norm.

The norms at different scales compare as follows. A derivative costs one factor of `h`:
`h ‖Df‖_{k,h} ≤ ‖f‖_{k+1,h}` (`TauCeti.mul_semiclassicalSobolevNorm_fderiv_le`). For `0 < h ≤ 1`
the semiclassical and unscaled norms satisfy
`hᵏ ‖f‖_{k,1} ≤ h^(n/2) ‖f‖_{k,h} ≤ ‖f‖_{k,1}`
(`TauCeti.pow_mul_semiclassicalSobolevNorm_one_le`,
`TauCeti.rpow_mul_semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_one`).

## Main definitions

* `TauCeti.semiclassicalSobolevNorm k h f`: the norm `h^(-n/2) ∑_{i ≤ k} hⁱ ‖Dⁱ f‖₂`.
* `TauCeti.semiclassicalSobolevNormOn k h s f`: the same norm with the `L²` norms taken over `s`.

## Main results

* `TauCeti.semiclassicalSobolevNorm_eq_comp_smul`: the semiclassical norm is the unscaled norm of
  the dilated function.
* `TauCeti.semiclassicalSobolevNorm_comp_inv_smul_sub`: a profile placed at scale `h` has the
  unit-scale norm of the profile.
* `TauCeti.semiclassicalSobolevNorm_sum_le`: the triangle inequality for finite sums.
* `TauCeti.exists_norm_le_mul_semiclassicalSobolevNorm`: the Sobolev embedding, uniformly in `h`.
* `TauCeti.exists_semiclassicalSobolevNorm_mul_le`: the algebra estimate, uniformly in `h`.
* `TauCeti.exists_semiclassicalSobolevNorm_bilinear_le`: the same for bilinear maps.
* `TauCeti.semiclassicalSobolevNorm_clm_comp_le`: composition with a continuous linear map.
* `TauCeti.mul_semiclassicalSobolevNorm_fderiv_le`: `h D` is bounded from order `k + 1` to
  order `k`.
* `TauCeti.mul_semiclassicalSobolevNorm_clm_comp_fderiv_le`: the same for a first-order operator
  `T ∘ D` with constant coefficients.
* `TauCeti.exists_semiclassicalSobolevNorm_sq_smul_clm_comp_fderiv_add_clm_apply_apply_le`:
  `h² T (D f) + L (g, u)`, for a multiplier `g` with semiclassical `Cᵏ` bounds, is bounded by
  `h ‖f‖_{k+1,h} + ‖u‖_{k,h}`, uniformly in `h`.
* `TauCeti.semiclassicalSobolevNorm_smul_le_of_le_left`: multipliers with semiclassical `Cᵏ`
  bounds are bounded, uniformly in `h`.
* `TauCeti.semiclassicalSobolevNorm_clm_apply_le_of_le_left`: the same for operator-valued
  multipliers.
* `TauCeti.semiclassicalSobolevNorm_smul_le_of_le_left_of_tsupport_subset`: scalar multipliers
  with semiclassical `Cᵏ` bounds supported in a set are bounded by the norm of the factor over
  that set.
* `TauCeti.tendsto_semiclassicalSobolevNormOn_compl_ball`: the norm over the complement of a
  ball tends to zero as the radius grows, for square-integrable derivatives.
* `TauCeti.sum_sq_le_rpow_mul_semiclassicalSobolevNorm_sq`,
  `TauCeti.rpow_mul_semiclassicalSobolevNorm_sq_le`: comparison with the square sums.

## References

* M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American
  Mathematical Society, 2012 (semiclassical Sobolev spaces).
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **semiclassical Sobolev norm** of order `k` at scale `h` of a function `f` on `E`,
`‖f‖_{k,h} = h^(-n/2) ∑_{i ≤ k} hⁱ ‖Dⁱ f‖₂` with `n = dim E`: the `L²` norms of the derivatives
through order `k`, each weighted by the power of `h` matching its order, against the volume
normalized by `h⁻ⁿ`. For a function `f` of class `Cᵏ` and `h > 0` it is the sum of the `L²` norms of
the derivatives of `f (h • ·)` (`TauCeti.semiclassicalSobolevNorm_eq_comp_smul`).

The value is meaningful only when `Dⁱ f ∈ L²` for all `i ≤ k`: `lpNorm` is `0` on a function
outside `L²` (`MeasureTheory.lpNorm_of_not_memLp`), so such a derivative contributes `0`. -/
def semiclassicalSobolevNorm (k : ℕ) (h : ℝ) (f : E → F) : ℝ :=
  h ^ (-(finrank ℝ E : ℝ) / 2) *
    ∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume

/-- The defining formula of the semiclassical norm,
`‖f‖_{k,h} = h^(-n/2) ∑_{i ≤ k} hⁱ ‖Dⁱ f‖₂`, valid at every scale `h`. -/
theorem semiclassicalSobolevNorm_def (k : ℕ) (h : ℝ) (f : E → F) :
    semiclassicalSobolevNorm k h f =
      h ^ (-(finrank ℝ E : ℝ) / 2) *
        ∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume :=
  (rfl)

/-- At scale one the semiclassical norm is the sum of the `L²` norms of the derivatives through
order `k`. -/
@[simp]
theorem semiclassicalSobolevNorm_one (k : ℕ) (f : E → F) :
    semiclassicalSobolevNorm k 1 f =
      ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i f) 2 volume := by
  simp [semiclassicalSobolevNorm]

/-- The semiclassical norm of the zero function vanishes. -/
@[simp]
theorem semiclassicalSobolevNorm_zero (k : ℕ) (h : ℝ) :
    semiclassicalSobolevNorm k h (0 : E → F) = 0 := by
  simp [semiclassicalSobolevNorm]

/-- The semiclassical norm is invariant under negation. -/
@[simp]
theorem semiclassicalSobolevNorm_neg (k : ℕ) (h : ℝ) (f : E → F) :
    semiclassicalSobolevNorm k h (-f) = semiclassicalSobolevNorm k h f := by
  simp [semiclassicalSobolevNorm, iteratedFDeriv_neg]

/-- **Homogeneity of the semiclassical norm.** `‖c f‖_{k,h} = |c| ‖f‖_{k,h}`. -/
theorem semiclassicalSobolevNorm_const_smul (k : ℕ) (h c : ℝ) (f : E → F) :
    semiclassicalSobolevNorm k h (c • f) = |c| * semiclassicalSobolevNorm k h f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [semiclassicalSobolevNorm, semiclassicalSobolevNorm, mul_left_comm |c|]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hD : iteratedFDeriv ℝ i (c • f) = c • iteratedFDeriv ℝ i f :=
    funext fun _ ↦
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 c hc)).iteratedFDeriv_comp_left
  rw [hD, lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, mul_left_comm]

/-- **The triangle inequality for the semiclassical norm.** For `f` and `g` of class `Cᵏ`, with
`Dⁱ f ∈ L²` for `i ≤ k`, and `h ≥ 0`, `‖f + g‖_{k,h} ≤ ‖f‖_{k,h} + ‖g‖_{k,h}`. -/
theorem semiclassicalSobolevNorm_add_le {k : ℕ} {f g : E → F} (hf : ContDiff ℝ k f)
    (hg : ContDiff ℝ k g) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) {h : ℝ} (hh : 0 ≤ h) :
    semiclassicalSobolevNorm k h (f + g) ≤
      semiclassicalSobolevNorm k h f + semiclassicalSobolevNorm k h g := by
  rw [semiclassicalSobolevNorm, semiclassicalSobolevNorm, semiclassicalSobolevNorm, ← mul_add,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (Real.rpow_nonneg hh _)
  have hi : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← mul_add, iteratedFDeriv_add (hf.of_le (by exact_mod_cast hi))
    (hg.of_le (by exact_mod_cast hi))]
  exact mul_le_mul_of_nonneg_left (lpNorm_add_le (hfm i hi) one_le_two) (pow_nonneg hh i)

/-- The triangle inequality for the semiclassical norm with bounds on the summands: for `f` and `g`
of class `Cᵏ` with square-integrable derivatives through order `k`, `‖f‖_{k,h} ≤ A`,
`‖g‖_{k,h} ≤ B` and `h ≥ 0`, the sum `f + g` is of class `Cᵏ` with square-integrable derivatives
through order `k` and `‖f + g‖_{k,h} ≤ A + B`. -/
theorem semiclassicalSobolevNorm_add_le_of_le {k : ℕ} {h A B : ℝ} {f g : E → F} (hh : 0 ≤ h)
    (hf : ContDiff ℝ k f) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2)
    (hfle : semiclassicalSobolevNorm k h f ≤ A) (hg : ContDiff ℝ k g)
    (hgm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) (hgle : semiclassicalSobolevNorm k h g ≤ B) :
    ContDiff ℝ k (f + g) ∧ (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (f + g)) 2) ∧
      semiclassicalSobolevNorm k h (f + g) ≤ A + B :=
  ⟨hf.add hg, fun i hi ↦ ContDiff.memLp_iteratedFDeriv_add (by exact_mod_cast hi) hf hg (hfm i hi)
    (hgm i hi), (semiclassicalSobolevNorm_add_le hf hg hfm hh).trans (add_le_add hfle hgle)⟩

theorem semiclassicalSobolevNorm_nonneg (k : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : E → F) :
    0 ≤ semiclassicalSobolevNorm k h f :=
  mul_nonneg (Real.rpow_nonneg hh _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hh i) lpNorm_nonneg)

/-- **The semiclassical norms increase with the order.** For `h ≥ 0` and `k ≤ l`,
`‖f‖_{k,h} ≤ ‖f‖_{l,h}`. -/
theorem semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_of_le {k l : ℕ} (hkl : k ≤ l)
    {h : ℝ} (hh : 0 ≤ h) (f : E → F) :
    semiclassicalSobolevNorm k h f ≤ semiclassicalSobolevNorm l h f :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hkl)) fun i _ _ ↦
      mul_nonneg (pow_nonneg hh i) lpNorm_nonneg) (Real.rpow_nonneg hh _)

/-- **Splitting off the order zero.** The semiclassical norm of order `k + 1` is the norm of order
`0` plus the weighted `L²` norms of the derivatives of orders `1, …, k + 1`,
`‖f‖_{k+1,h} = ‖f‖_{0,h} + h^(-n/2) ∑_{i ≤ k} h^(i+1) ‖D^(i+1) f‖₂`. -/
theorem semiclassicalSobolevNorm_succ_eq (k : ℕ) (h : ℝ) (f : E → F) :
    semiclassicalSobolevNorm (k + 1) h f =
      semiclassicalSobolevNorm 0 h f + h ^ (-(finrank ℝ E : ℝ) / 2) *
        ∑ i ∈ Finset.range (k + 1), h ^ (i + 1) * lpNorm (iteratedFDeriv ℝ (i + 1) f) 2 volume := by
  rw [semiclassicalSobolevNorm_def, semiclassicalSobolevNorm_def, Finset.sum_range_succ' _ (k + 1),
    mul_add, add_comm, zero_add, Finset.sum_range_one]

/-- **The triangle inequality for finite sums.** For functions `fⱼ` of class `Cᵏ`, with
`Dⁱ fⱼ ∈ L²` for `i ≤ k`, and `h ≥ 0`, `‖∑ⱼ fⱼ‖_{k,h} ≤ ∑ⱼ ‖fⱼ‖_{k,h}`. -/
theorem semiclassicalSobolevNorm_sum_le {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → E → F}
    (hf : ∀ j ∈ s, ContDiff ℝ k (f j))
    (hfm : ∀ j ∈ s, ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (f j)) 2) {h : ℝ} (hh : 0 ≤ h) :
    semiclassicalSobolevNorm k h (fun x ↦ ∑ j ∈ s, f j x) ≤
      ∑ j ∈ s, semiclassicalSobolevNorm k h (f j) := by
  simp only [semiclassicalSobolevNorm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh _)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← Finset.mul_sum, iteratedFDeriv_sum fun j hj ↦ (hf j hj).of_le (by exact_mod_cast hi)]
  exact mul_le_mul_of_nonneg_left (lpNorm_sum_le (fun j hj ↦ hfm j hj i hi) one_le_two)
    (pow_nonneg hh i)

/-- **Translation invariance of the semiclassical norm.** `‖f (· - a)‖_{k,h} = ‖f‖_{k,h}`. -/
@[simp]
theorem semiclassicalSobolevNorm_comp_sub (k : ℕ) (h : ℝ) (f : E → F) (a : E) :
    semiclassicalSobolevNorm k h (fun x ↦ f (x - a)) = semiclassicalSobolevNorm k h f := by
  simp only [semiclassicalSobolevNorm, iteratedFDeriv_comp_sub', lpNorm_comp_sub_right]

/-- Multiplying the semiclassical norm by `h^(n/2)` removes the volume normalization:
`h^(n/2) ‖f‖_{k,h} = ∑_{i ≤ k} hⁱ ‖Dⁱ f‖₂`. -/
theorem rpow_mul_semiclassicalSobolevNorm (k : ℕ) {h : ℝ} (hh : 0 < h) (f : E → F) :
    h ^ ((finrank ℝ E : ℝ) / 2) * semiclassicalSobolevNorm k h f =
      ∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume := by
  rw [semiclassicalSobolevNorm, ← mul_assoc, ← Real.rpow_add hh]
  simp [neg_div]

/-- **The semiclassical norm is the norm of the dilated function.** For `f` of class `Cᵏ` and
`h > 0`, `‖f‖_{k,h} = ∑_{i ≤ k} ‖Dⁱ(f (h • ·))‖₂`. -/
theorem semiclassicalSobolevNorm_eq_comp_smul {k : ℕ} {f : E → F} (hf : ContDiff ℝ k f) {h : ℝ}
    (hh : 0 < h) :
    semiclassicalSobolevNorm k h f = semiclassicalSobolevNorm k 1 fun x ↦ f (h • x) := by
  rw [semiclassicalSobolevNorm_one, semiclassicalSobolevNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : (i : ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Measure.lpNorm_iteratedFDeriv_comp_smul volume (hf.of_le (by exact_mod_cast hi)) hh.ne',
    abs_of_pos hh, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hh]
  congr 2
  simp only [ENNReal.toReal_ofNat]
  ring

/-- **A profile placed at scale `h` has the unit-scale norm of the profile.** For `g` of class `Cᵏ`,
`h > 0` and any centre `x`, `‖g (h⁻¹ • (· - x))‖_{k,h} = ‖g‖_{k,1}`. -/
theorem semiclassicalSobolevNorm_comp_inv_smul_sub {k : ℕ} {g : E → F} (hg : ContDiff ℝ k g)
    {h : ℝ} (hh : 0 < h) (x : E) :
    semiclassicalSobolevNorm k h (fun y ↦ g (h⁻¹ • (y - x))) = semiclassicalSobolevNorm k 1 g := by
  rw [semiclassicalSobolevNorm_eq_comp_smul (hg.comp_inv_smul_sub h x) hh]
  have : (fun z ↦ g (h⁻¹ • (h • z - x))) = fun z ↦ g (z - h⁻¹ • x) := by
    ext z
    rw [smul_sub, inv_smul_smul₀ hh.ne']
  rw [this, semiclassicalSobolevNorm_comp_sub]

/-- **Composition with a fixed continuous linear map.** For `f` of class `Cᵏ` with
square-integrable derivatives through order `k`, a continuous linear map `L` and `h ≥ 0`, the
derivatives of `L ∘ f` through order `k` are square integrable and
`‖L ∘ f‖_{k,h} ≤ ‖L‖ ‖f‖_{k,h}`. -/
theorem semiclassicalSobolevNorm_clm_comp_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {k : ℕ} {f : E → F} (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) {h : ℝ} (hh : 0 ≤ h) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (L ∘ f)) 2) ∧
      semiclassicalSobolevNorm k h (L ∘ f) ≤ ‖L‖ * semiclassicalSobolevNorm k h f := by
  refine ⟨fun i hi ↦ L.memLp_iteratedFDeriv_comp_left hf (by exact_mod_cast hi) (hfm i hi), ?_⟩
  rw [semiclassicalSobolevNorm, semiclassicalSobolevNorm, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hL := L.lpNorm_iteratedFDeriv_comp_left_le hf (by exact_mod_cast hi) (hfm i hi)
  calc h ^ i * lpNorm (iteratedFDeriv ℝ i (L ∘ f)) 2 volume
      ≤ h ^ i * (‖L‖ * lpNorm (iteratedFDeriv ℝ i f) 2 volume) :=
        mul_le_mul_of_nonneg_left hL (pow_nonneg hh i)
    _ = ‖L‖ * (h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume) := by ring

/-- For `f` of class `Cᵏ` with square-integrable derivatives through order `k`, the dilated
function `f (h • ·)`, `h ≠ 0`, is of class `Cᵏ` with square-integrable derivatives through
order `k`. -/
private theorem contDiff_comp_smul_and_memLp {k : ℕ} {f : E → F} (hf : ContDiff ℝ k f)
    (hm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) {h : ℝ} (hh : h ≠ 0) :
    ContDiff ℝ k (fun x ↦ f (h • x)) ∧
      ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun x ↦ f (h • x)) 2 :=
  ⟨hf.comp (contDiff_const_smul h), fun i hi ↦
    (hm i hi).iteratedFDeriv_comp_smul (hf.of_le (by exact_mod_cast hi)) hh⟩

/-- **The Sobolev embedding, uniformly in the scale.** If `2k > dim E`, there is a constant `C ≥ 0`
such that for every `h > 0` and every function `f` of class `Cᵏ` with square-integrable
derivatives through order `k`, `‖f(x)‖ ≤ C ‖f‖_{k,h}` at every point. The function may take values
in any real normed space `F`. -/
theorem exists_norm_le_mul_semiclassicalSobolevNorm {k : ℕ} (hk : finrank ℝ E < 2 * k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f : E → F, ContDiff ℝ k f →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) →
        ∀ x, ‖f x‖ ≤ C * semiclassicalSobolevNorm k h f := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_sum_lpNorm_iteratedFDeriv (E := E) hk
  refine ⟨max C 0, le_max_right C 0, fun h hh f hf hm x ↦ ?_⟩
  -- The real-valued case.
  have hreal : ∀ g : E → ℝ, ContDiff ℝ k g → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) →
      ‖g x‖ ≤ max C 0 * semiclassicalSobolevNorm k h g := fun g hg hgm ↦ by
    obtain ⟨hg', hm'⟩ := contDiff_comp_smul_and_memLp hg hgm hh.ne'
    have := hC _ hg' hm' (h⁻¹ • x)
    rw [smul_inv_smul₀ hh.ne', ← semiclassicalSobolevNorm_one,
      ← semiclassicalSobolevNorm_eq_comp_smul hg hh] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (semiclassicalSobolevNorm_nonneg k hh.le g))
  -- A dual vector `L` of norm at most one with `L (f x) = ‖f x‖`.
  obtain ⟨L, hL, hLx⟩ := exists_dual_vector'' ℝ (f x)
  obtain ⟨hLm, hLle⟩ := semiclassicalSobolevNorm_clm_comp_le L hf hm hh.le
  calc ‖f x‖ = ‖(L ∘ f) x‖ := by simp [hLx]
    _ ≤ max C 0 * semiclassicalSobolevNorm k h (L ∘ f) := hreal _ (L.contDiff.comp hf) hLm
    _ ≤ max C 0 * (1 * semiclassicalSobolevNorm k h f) :=
        mul_le_mul_of_nonneg_left (hLle.trans (mul_le_mul_of_nonneg_right hL
          (semiclassicalSobolevNorm_nonneg k hh.le f))) (le_max_right C 0)
    _ = max C 0 * semiclassicalSobolevNorm k h f := by rw [one_mul]

/-- **The algebra estimate, uniformly in the scale.** If `2k > dim E`, there is a constant `C ≥ 0`
such that for every `h > 0` and all functions `f` and `g` of class `Cᵏ` with square-integrable
derivatives through order `k`, the derivatives of `f g` through order `k` are square integrable
and `‖f g‖_{k,h} ≤ C ‖f‖_{k,h} ‖g‖_{k,h}`. -/
theorem exists_semiclassicalSobolevNorm_mul_le {k : ℕ} (hk : finrank ℝ E < 2 * k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f g : E → ℝ, ContDiff ℝ k f → ContDiff ℝ k g →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (f * g)) 2) ∧
        semiclassicalSobolevNorm k h (f * g) ≤
          C * semiclassicalSobolevNorm k h f * semiclassicalSobolevNorm k h g := by
  obtain ⟨C, hC⟩ := exists_sum_lpNorm_iteratedFDeriv_mul_le (E := E) (p := 2)
    (by rw [ENNReal.toReal_ofNat, mul_comm]; exact_mod_cast hk)
  refine ⟨max C 0, le_max_right C 0, fun h hh f g hf hg hfm hgm ↦ ?_⟩
  obtain ⟨hf', hfm'⟩ := contDiff_comp_smul_and_memLp hf hfm hh.ne'
  obtain ⟨hg', hgm'⟩ := contDiff_comp_smul_and_memLp hg hgm hh.ne'
  -- The product of the dilations is the dilation of the product.
  have hcomp : (fun x ↦ (f * g) (h • x)) = (fun x ↦ f (h • x)) * fun x ↦ g (h • x) :=
    funext fun _ ↦ by simp only [Pi.mul_apply]
  have hEq : semiclassicalSobolevNorm k h (f * g) =
      semiclassicalSobolevNorm k 1 ((fun x ↦ f (h • x)) * fun x ↦ g (h • x)) := by
    rw [← hcomp]
    exact semiclassicalSobolevNorm_eq_comp_smul (hf.mul hg) hh
  refine ⟨(hC f g hf hg hfm hgm).1, ?_⟩
  rw [hEq, semiclassicalSobolevNorm_eq_comp_smul hf hh, semiclassicalSobolevNorm_eq_comp_smul hg hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (semiclassicalSobolevNorm_nonneg k zero_le_one _))
    (semiclassicalSobolevNorm_nonneg k zero_le_one _))
  simpa only [semiclassicalSobolevNorm_one] using (hC _ _ hf' hg' hfm' hgm').2

/-- **A derivative costs one factor of the scale.** For `h ≥ 0`,
`h ‖Df‖_{k,h} ≤ ‖f‖_{k+1,h}`: the operator `h D` is bounded, with norm at most one, from order
`k + 1` to order `k`. -/
theorem mul_semiclassicalSobolevNorm_fderiv_le {k : ℕ} {f : E → F} {h : ℝ} (hh : 0 ≤ h) :
    h * semiclassicalSobolevNorm k h (fderiv ℝ f) ≤ semiclassicalSobolevNorm (k + 1) h f := by
  -- The derivatives of `Df` have the norms of the derivatives of `f` of one order higher: the
  -- latter are the former followed by a linear isometry equivalence.
  have hD : ∀ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i (fderiv ℝ f)) 2 volume =
      lpNorm (iteratedFDeriv ℝ (i + 1) f) 2 volume := fun i _ ↦ by
    rw [iteratedFDeriv_succ_eq_comp_right' f]
    set L := (continuousMultilinearCurryRightEquiv' ℝ i E F).symm
    by_cases hm : AEStronglyMeasurable (iteratedFDeriv ℝ i (fderiv ℝ f)) volume
    · rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_norm_ae (g := L ∘ _) hm
        (L.continuous.comp_aestronglyMeasurable hm) (.of_forall fun x ↦ (L.norm_map _).symm)]
    · rw [lpNorm_of_not_aestronglyMeasurable hm, lpNorm_of_not_aestronglyMeasurable (f := L ∘ _)
        fun hL ↦ hm (L.isometry.isEmbedding.aestronglyMeasurable_comp_iff.1 hL)]
  unfold semiclassicalSobolevNorm
  rw [Finset.sum_range_succ' _ (k + 1)]
  have hsum : h * ∑ i ∈ Finset.range (k + 1),
        h ^ i * lpNorm (iteratedFDeriv ℝ i (fderiv ℝ f)) 2 volume =
      ∑ i ∈ Finset.range (k + 1), h ^ (i + 1) * lpNorm (iteratedFDeriv ℝ (i + 1) f) 2 volume := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hD i hi, pow_succ]
    ring
  calc h * (h ^ (-(finrank ℝ E : ℝ) / 2) * ∑ i ∈ Finset.range (k + 1),
          h ^ i * lpNorm (iteratedFDeriv ℝ i (fderiv ℝ f)) 2 volume)
      = h ^ (-(finrank ℝ E : ℝ) / 2) * ∑ i ∈ Finset.range (k + 1),
          h ^ (i + 1) * lpNorm (iteratedFDeriv ℝ (i + 1) f) 2 volume := by
        rw [← hsum]
        ring
    _ ≤ h ^ (-(finrank ℝ E : ℝ) / 2) * (∑ i ∈ Finset.range (k + 1),
          h ^ (i + 1) * lpNorm (iteratedFDeriv ℝ (i + 1) f) 2 volume +
          h ^ 0 * lpNorm (iteratedFDeriv ℝ 0 f) 2 volume) := by
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (Real.rpow_nonneg hh _)
        exact mul_nonneg (pow_nonneg hh 0) lpNorm_nonneg

/-- **Comparison with the unscaled norm from above.** For `0 ≤ h ≤ 1`,
`h^(n/2) ‖f‖_{k,h} ≤ ‖f‖_{k,1}`. -/
theorem rpow_mul_semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_one (k : ℕ) {h : ℝ}
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (f : E → F) :
    h ^ ((finrank ℝ E : ℝ) / 2) * semiclassicalSobolevNorm k h f ≤
      semiclassicalSobolevNorm k 1 f := by
  have hle : ∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume ≤
      semiclassicalSobolevNorm k 1 f := by
    rw [semiclassicalSobolevNorm_one]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_left lpNorm_nonneg (pow_le_one₀ hh hh₁)
  rcases hh.lt_or_eq with hh | rfl
  · rwa [rpow_mul_semiclassicalSobolevNorm k hh]
  -- At scale zero the left side vanishes, unless `E` is zero dimensional.
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · simpa [semiclassicalSobolevNorm_def, hn] using hle
  · rw [Real.zero_rpow (by positivity), zero_mul, semiclassicalSobolevNorm_one]
    exact Finset.sum_nonneg fun i _ ↦ lpNorm_nonneg

/-- **Comparison with the unscaled norm from below.** For `0 < h ≤ 1`,
`hᵏ ‖f‖_{k,1} ≤ h^(n/2) ‖f‖_{k,h}`: the derivative of order `i ≤ k` loses at most `hᵏ⁻ⁱ ≤ 1`
relative to the top order. -/
theorem pow_mul_semiclassicalSobolevNorm_one_le (k : ℕ) {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (f : E → F) :
    h ^ k * semiclassicalSobolevNorm k 1 f ≤
      h ^ ((finrank ℝ E : ℝ) / 2) * semiclassicalSobolevNorm k h f := by
  rw [rpow_mul_semiclassicalSobolevNorm k hh, semiclassicalSobolevNorm_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hh.le hh₁ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) lpNorm_nonneg

/-- The square of the semiclassical norm, with the volume normalization removed, is the square of
the sum `∑_{i ≤ k} hⁱ ‖Dⁱ f‖₂`: `hⁿ ‖f‖_{k,h}² = (∑_{i ≤ k} hⁱ ‖Dⁱ f‖₂)²`. -/
theorem rpow_mul_semiclassicalSobolevNorm_sq (k : ℕ) {h : ℝ} (hh : 0 < h) (f : E → F) :
    h ^ (finrank ℝ E : ℝ) * semiclassicalSobolevNorm k h f ^ 2 =
      (∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume) ^ 2 := by
  rw [← rpow_mul_semiclassicalSobolevNorm k hh, mul_pow]
  congr 1
  rw [← Real.rpow_natCast (h ^ _) 2, ← Real.rpow_mul hh.le]
  norm_num

/-- **The Hilbert sum below the semiclassical norm.** The sum of squares
`∑_{i ≤ k} (hⁱ ‖Dⁱ f‖₂)²` is at most `hⁿ ‖f‖_{k,h}²`. -/
theorem sum_sq_le_rpow_mul_semiclassicalSobolevNorm_sq (k : ℕ) {h : ℝ} (hh : 0 < h)
    (f : E → F) :
    ∑ i ∈ Finset.range (k + 1), (h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume) ^ 2 ≤
      h ^ (finrank ℝ E : ℝ) * semiclassicalSobolevNorm k h f ^ 2 := by
  rw [rpow_mul_semiclassicalSobolevNorm_sq k hh]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hh.le i) lpNorm_nonneg

/-- **The Hilbert sum above the semiclassical norm.** `hⁿ ‖f‖_{k,h}²` is at most `k + 1` times
the sum of squares `∑_{i ≤ k} (hⁱ ‖Dⁱ f‖₂)²`, by the Cauchy–Schwarz inequality. -/
theorem rpow_mul_semiclassicalSobolevNorm_sq_le (k : ℕ) {h : ℝ} (hh : 0 < h) (f : E → F) :
    h ^ (finrank ℝ E : ℝ) * semiclassicalSobolevNorm k h f ^ 2 ≤
      (k + 1) * ∑ i ∈ Finset.range (k + 1),
        (h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume) ^ 2 := by
  rw [rpow_mul_semiclassicalSobolevNorm_sq k hh]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1))
    (f := fun i ↦ h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 volume)

/-- **Square sums under a semiclassical bound.** If `‖φ‖_{k,h} ≤ C ‖u‖_{k,h}` and `h > 0`, then the
square sum `∑_{j ≤ k} (hʲ ‖Dʲ φ‖₂)²` is at most `(k + 1) C²` times that of `u`. -/
theorem sum_sq_le_mul_sum_sq_of_semiclassicalSobolevNorm_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (k : ℕ) {h C : ℝ} (hh : 0 < h) {φ : E → G} {u : E → F}
    (hle : semiclassicalSobolevNorm k h φ ≤ C * semiclassicalSobolevNorm k h u) :
    ∑ j ∈ Finset.range (k + 1), (h ^ j * lpNorm (iteratedFDeriv ℝ j φ) 2 volume) ^ 2 ≤
      (k + 1) * C ^ 2 *
        ∑ j ∈ Finset.range (k + 1), (h ^ j * lpNorm (iteratedFDeriv ℝ j u) 2 volume) ^ 2 := by
  have hsq : semiclassicalSobolevNorm k h φ ^ 2 ≤ C ^ 2 * semiclassicalSobolevNorm k h u ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (semiclassicalSobolevNorm_nonneg k hh.le φ) hle 2
  have hn : 0 ≤ h ^ (finrank ℝ E : ℝ) := Real.rpow_nonneg hh.le _
  calc _ ≤ h ^ (finrank ℝ E : ℝ) * semiclassicalSobolevNorm k h φ ^ 2 :=
        sum_sq_le_rpow_mul_semiclassicalSobolevNorm_sq k hh φ
    _ ≤ C ^ 2 * (h ^ (finrank ℝ E : ℝ) * semiclassicalSobolevNorm k h u ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hsq hn]
    _ ≤ C ^ 2 * ((k + 1) * ∑ j ∈ Finset.range (k + 1),
          (h ^ j * lpNorm (iteratedFDeriv ℝ j u) 2 volume) ^ 2) :=
        mul_le_mul_of_nonneg_left (rpow_mul_semiclassicalSobolevNorm_sq_le k hh u) (sq_nonneg C)
    _ = _ := by ring

/-! ### The squared norm and the scaled jet -/

/-- The square of the semiclassical norm, `‖g‖²_{k,h} = h⁻ⁿ (∑_{i ≤ k} hⁱ ‖Dⁱ g‖₂)²`. -/
theorem sq_semiclassicalSobolevNorm {k : ℕ} {h : ℝ} (hh : 0 ≤ h) (g : E → F) :
    semiclassicalSobolevNorm k h g ^ 2 = h ^ (-(finrank ℝ E : ℝ)) *
      (∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i g) 2 volume) ^ 2 := by
  rw [semiclassicalSobolevNorm_def, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hh]
  norm_num

/-- The square of a weighted `L²` norm of a derivative is the integral of the square of the
weighted pointwise norm. -/
private theorem sq_pow_mul_lpNorm_iteratedFDeriv {g : E → F} {i : ℕ}
    (hm : MemLp (iteratedFDeriv ℝ i g) 2) (h : ℝ) :
    (h ^ i * lpNorm (iteratedFDeriv ℝ i g) 2 volume) ^ 2 =
      ∫ y, (h ^ i * ‖iteratedFDeriv ℝ i g y‖) ^ 2 := by
  have h2 := lpNorm_natCast_pow_eq_integral_norm_pow hm.aestronglyMeasurable two_ne_zero
  rw [Nat.cast_ofNat] at h2
  rw [mul_pow, h2, ← integral_const_mul]
  simp only [mul_pow]

/-- The weighted pointwise norm of a square-integrable derivative is square integrable. -/
private theorem integrable_sq_pow_mul_norm_iteratedFDeriv {g : E → F} {i : ℕ}
    (hm : MemLp (iteratedFDeriv ℝ i g) 2) (h : ℝ) :
    Integrable fun y ↦ (h ^ i * ‖iteratedFDeriv ℝ i g y‖) ^ 2 :=
  (hm.norm.const_mul (h ^ i)).integrable_sq

/-- The square of the scaled jet `y ↦ ∑_{i ≤ k} hⁱ ‖Dⁱ g y‖` of a function with square-integrable
derivatives through order `k` is integrable. -/
theorem integrable_sq_sum_pow_mul_norm_iteratedFDeriv {k : ℕ} {g : E → F}
    (hm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) (h : ℝ) :
    Integrable fun y ↦ (∑ i ∈ Finset.range (k + 1), h ^ i * ‖iteratedFDeriv ℝ i g y‖) ^ 2 :=
  (memLp_finsetSum _ fun i hi ↦
    ((hm i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).norm.const_mul (h ^ i))).integrable_sq

/-- **The norm from the scaled jet.** For `g` with square-integrable derivatives through order `k`
and `h ≥ 0`, the squared semiclassical norm is at most `k + 1` times `h⁻ⁿ` times the integral of
the square of the scaled jet `y ↦ ∑_{i ≤ k} hⁱ ‖Dⁱ g y‖`. -/
theorem sq_semiclassicalSobolevNorm_le_integral {k : ℕ} {h : ℝ} {g : E → F}
    (hm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) (hh : 0 ≤ h) :
    semiclassicalSobolevNorm k h g ^ 2 ≤ (k + 1) * (h ^ (-(finrank ℝ E : ℝ)) *
      ∫ y, (∑ i ∈ Finset.range (k + 1), h ^ i * ‖iteratedFDeriv ℝ i g y‖) ^ 2) := by
  have hm' (i) (hi : i ∈ Finset.range (k + 1)) := hm i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [sq_semiclassicalSobolevNorm hh, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh _)
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1))).trans ?_
  rw [Finset.card_range, Nat.cast_add_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_congr rfl fun i hi ↦ sq_pow_mul_lpNorm_iteratedFDeriv (hm' i hi) h,
    ← integral_finsetSum _ fun i hi ↦ integrable_sq_pow_mul_norm_iteratedFDeriv (hm' i hi) h]
  exact integral_mono (integrable_finsetSum _ fun i hi ↦
    integrable_sq_pow_mul_norm_iteratedFDeriv (hm' i hi) h)
    (integrable_sq_sum_pow_mul_norm_iteratedFDeriv hm h)
    fun y ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity

/-- **The scaled jet from the norm.** For `g` with square-integrable derivatives through order `k`
and `h ≥ 0`, `h⁻ⁿ` times the integral of the square of the scaled jet
`y ↦ ∑_{i ≤ k} hⁱ ‖Dⁱ g y‖` is at most `k + 1` times the squared semiclassical norm. -/
theorem integral_le_sq_semiclassicalSobolevNorm {k : ℕ} {h : ℝ} {g : E → F}
    (hm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) (hh : 0 ≤ h) :
    h ^ (-(finrank ℝ E : ℝ)) *
        ∫ y, (∑ i ∈ Finset.range (k + 1), h ^ i * ‖iteratedFDeriv ℝ i g y‖) ^ 2 ≤
      (k + 1) * semiclassicalSobolevNorm k h g ^ 2 := by
  have hm' (i) (hi : i ∈ Finset.range (k + 1)) := hm i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [sq_semiclassicalSobolevNorm hh, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh _)
  calc ∫ y, (∑ i ∈ Finset.range (k + 1), h ^ i * ‖iteratedFDeriv ℝ i g y‖) ^ 2
      ≤ ∫ y, (k + 1 : ℝ) * ∑ i ∈ Finset.range (k + 1), (h ^ i * ‖iteratedFDeriv ℝ i g y‖) ^ 2 := by
        refine integral_mono (integrable_sq_sum_pow_mul_norm_iteratedFDeriv hm h)
          ((integrable_finsetSum _ fun i hi ↦
            integrable_sq_pow_mul_norm_iteratedFDeriv (hm' i hi) h).const_mul _) fun y ↦ ?_
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1))
          (f := fun i ↦ h ^ i * ‖iteratedFDeriv ℝ i g y‖)
    _ = (k + 1) * ∑ i ∈ Finset.range (k + 1),
          (h ^ i * lpNorm (iteratedFDeriv ℝ i g) 2 volume) ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i hi ↦
          integrable_sq_pow_mul_norm_iteratedFDeriv (hm' i hi) h,
          Finset.sum_congr rfl fun i hi ↦ sq_pow_mul_lpNorm_iteratedFDeriv (hm' i hi) h]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
          mul_nonneg (pow_nonneg hh i) lpNorm_nonneg) (by positivity)

/-! ### The semiclassical norm over a set -/

/-- The **semiclassical Sobolev norm over a set** `s` of order `k` at scale `h`,
`‖f‖_{k,h,s} = h^(-n/2) ∑_{i ≤ k} hⁱ ‖Dⁱ f‖_{L²(s)}` with `n = dim E`: the semiclassical norm
(`TauCeti.semiclassicalSobolevNorm`) with the `L²` norms of the derivatives taken over `s` only.
It reads the derivatives of `f` at the points of `s` alone, so it measures a field that is
controlled on `s`, such as a ball, and arbitrary elsewhere. Over `Set.univ` it is the
semiclassical norm (`TauCeti.semiclassicalSobolevNormOn_univ`). -/
def semiclassicalSobolevNormOn (k : ℕ) (h : ℝ) (s : Set E) (f : E → F) : ℝ :=
  h ^ (-(finrank ℝ E : ℝ) / 2) *
    ∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 (volume.restrict s)

/-- The defining formula of the semiclassical norm over a set,
`‖f‖_{k,h,s} = h^(-n/2) ∑_{i ≤ k} hⁱ ‖Dⁱ f‖_{L²(s)}`. -/
theorem semiclassicalSobolevNormOn_def (k : ℕ) (h : ℝ) (s : Set E) (f : E → F) :
    semiclassicalSobolevNormOn k h s f =
      h ^ (-(finrank ℝ E : ℝ) / 2) *
        ∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i f) 2 (volume.restrict s) :=
  (rfl)

/-- Over the whole space, the semiclassical norm over a set is the semiclassical norm. -/
@[simp]
theorem semiclassicalSobolevNormOn_univ (k : ℕ) (h : ℝ) (f : E → F) :
    semiclassicalSobolevNormOn k h Set.univ f = semiclassicalSobolevNorm k h f := by
  simp [semiclassicalSobolevNormOn, semiclassicalSobolevNorm]

theorem semiclassicalSobolevNormOn_nonneg (k : ℕ) {h : ℝ} (hh : 0 ≤ h) (s : Set E) (f : E → F) :
    0 ≤ semiclassicalSobolevNormOn k h s f :=
  mul_nonneg (Real.rpow_nonneg hh _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hh i) lpNorm_nonneg)

/-- **The semiclassical norm over a set increases with the set.** For `h ≥ 0`, `s ⊆ t` and
`Dⁱ f ∈ L²(t)` for `i ≤ k`, `‖f‖_{k,h,s} ≤ ‖f‖_{k,h,t}`. -/
theorem semiclassicalSobolevNormOn_mono_set {k : ℕ} {h : ℝ} (hh : 0 ≤ h) {s t : Set E}
    (hst : s ⊆ t) {f : E → F} (hf : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict t)) :
    semiclassicalSobolevNormOn k h s f ≤ semiclassicalSobolevNormOn k h t f :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (lpNorm_mono_measure (hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
      (Measure.restrict_mono_set volume hst)) (pow_nonneg hh i)) (Real.rpow_nonneg hh _)

/-- The semiclassical norm over a set is at most the semiclassical norm, for `h ≥ 0` and
`Dⁱ f ∈ L²` for `i ≤ k`. -/
theorem semiclassicalSobolevNormOn_le_semiclassicalSobolevNorm {k : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (s : Set E) {f : E → F} (hf : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) :
    semiclassicalSobolevNormOn k h s f ≤ semiclassicalSobolevNorm k h f := by
  simpa using semiclassicalSobolevNormOn_mono_set hh (Set.subset_univ s)
    (by simpa only [Measure.restrict_univ] using hf)

open Filter Topology in
/-- **The tail of the semiclassical norm.** If `Dⁱ f ∈ L²` for `i ≤ k`, the semiclassical norm of
`f` outside the ball of radius `r` about `x` tends to zero as `r → ∞`, at every scale `h`. -/
theorem tendsto_semiclassicalSobolevNormOn_compl_ball {k : ℕ} (h : ℝ) {f : E → F}
    (hf : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (x : E) :
    Tendsto (fun r ↦ semiclassicalSobolevNormOn k h (Metric.ball x r)ᶜ f) atTop (𝓝 0) := by
  have key (i : ℕ) (hi : i ∈ Finset.range (k + 1)) : Tendsto (fun r ↦ h ^ i *
      lpNorm (iteratedFDeriv ℝ i f) 2 (volume.restrict (Metric.ball x r)ᶜ)) atTop (𝓝 0) := by
    have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_restrict_compl_ball ENNReal.ofNat_ne_top
        (hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) x)
    simpa only [← toReal_eLpNorm, Function.comp_def, ENNReal.toReal_zero, mul_zero] using
      hlim.const_mul (h ^ i)
  simpa [semiclassicalSobolevNormOn] using
    (tendsto_finsetSum _ key).const_mul (h ^ (-(finrank ℝ E : ℝ) / 2))

/-! ### Multipliers with semiclassical `Cᵏ` bounds -/

section Multiplier

variable {k : ℕ} {h B : ℝ}

/-- If `Dⁿ φ` vanishes off a null measurable set `s` for `n ≤ k`, the pointwise bound
`hⁿ ‖Dⁿ φ‖ ≤ 2ᵏ B ∑_{j ≤ k} hʲ ‖Dʲ u‖` holds for `n ≤ k`, and `Dʲ u ∈ L²(s)` for `j ≤ k`, then the
derivatives of `φ` through order `k` are square integrable and
`‖φ‖_{k,h} ≤ (k + 1) 2ᵏ B ‖u‖_{k,h,s}`. -/
private theorem memLp_and_semiclassicalSobolevNorm_le_of_le_on {G G' : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {u : E → G} {φ : E → G'} {s : Set E} (hs : NullMeasurableSet s) (hφ : ContDiff ℝ k φ)
    (hum : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i u) 2 (volume.restrict s)) (hh : 0 < h)
    (hB0 : 0 ≤ B) (hφs : ∀ n ≤ k, ∀ x ∉ s, iteratedFDeriv ℝ n φ x = 0)
    (hle : ∀ n ≤ k, ∀ x, h ^ n * ‖iteratedFDeriv ℝ n φ x‖ ≤
      2 ^ k * B * ∑ j ∈ Finset.range (k + 1), h ^ j * ‖iteratedFDeriv ℝ j u x‖) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i φ) 2) ∧
      semiclassicalSobolevNorm k h φ ≤
        (k + 1) * 2 ^ k * B * semiclassicalSobolevNormOn k h s u := by
  have hum' (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      MemLp (fun x ↦ ‖iteratedFDeriv ℝ j u x‖) 2 (volume.restrict s) :=
    (hum j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).norm
  -- The pointwise bound, cut off to `s` and integrated: `Dⁿ φ ∈ L²` with
  -- `hⁿ ‖Dⁿ φ‖₂ ≤ 2ᵏ B ∑_{j ≤ k} hʲ ‖‖Dʲ u‖‖_{L²(s)}`.
  set Ψ : E → ℝ := (2 ^ k * B) • ∑ j ∈ Finset.range (k + 1),
    h ^ j • fun x ↦ ‖iteratedFDeriv ℝ j u x‖ with hΨ
  have hΨm : MemLp (s.indicator Ψ) 2 := (memLp_indicator_iff_restrict hs).2
    ((memLp_finsetSum' _ fun j hj ↦ (hum' j hj).const_smul (h ^ j)).const_smul _)
  have key (n : ℕ) (hn : n ≤ k) :
      MemLp (iteratedFDeriv ℝ n φ) 2 ∧
        h ^ n * lpNorm (iteratedFDeriv ℝ n φ) 2 volume ≤
          2 ^ k * B * ∑ j ∈ Finset.range (k + 1),
            h ^ j * lpNorm (fun x ↦ ‖iteratedFDeriv ℝ j u x‖) 2 (volume.restrict s) := by
    have hle' (x : E) : ‖(h ^ n • iteratedFDeriv ℝ n φ) x‖ ≤ s.indicator Ψ x := by
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (pow_nonneg hh.le n)]
        simpa [hΨ, Finset.sum_apply] using hle n hn x
      · rw [Set.indicator_of_notMem hx, Pi.smul_apply, hφs n hn x hx, smul_zero, norm_zero]
    have hm : MemLp (h ^ n • iteratedFDeriv ℝ n φ) 2 :=
      hΨm.of_le ((hφ.continuous_iteratedFDeriv (by exact_mod_cast hn)).const_smul _
        |>.aestronglyMeasurable) (.of_forall fun x ↦ (hle' x).trans (le_abs_self _))
    refine ⟨by simpa [(pow_pos hh n).ne'] using hm.const_smul (h ^ n)⁻¹, ?_⟩
    rw [← lpNorm_const_smul_of_nonneg (pow_nonneg hh.le n)]
    refine (lpNorm_mono_real hΨm hle').trans ?_
    have hind : lpNorm (s.indicator Ψ) 2 volume = lpNorm Ψ 2 (volume.restrict s) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hs]
    rw [hind, hΨ, lpNorm_const_smul_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((lpNorm_sum_le (fun j hj ↦ (hum' j hj).const_smul _)
      one_le_two).trans (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
    rw [lpNorm_const_smul_of_nonneg (pow_nonneg hh.le j)]
  refine ⟨fun i hi ↦ (key i hi).1, ?_⟩
  have hsum : ∑ j ∈ Finset.range (k + 1), h ^ j * lpNorm (fun x ↦ ‖iteratedFDeriv ℝ j u x‖) 2
      (volume.restrict s) = ∑ j ∈ Finset.range (k + 1),
        h ^ j * lpNorm (iteratedFDeriv ℝ j u) 2 (volume.restrict s) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [lpNorm_norm (hum j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).aestronglyMeasurable]
  rw [semiclassicalSobolevNorm, semiclassicalSobolevNormOn, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.le _)
  calc ∑ n ∈ Finset.range (k + 1), h ^ n * lpNorm (iteratedFDeriv ℝ n φ) 2 volume
      ≤ ∑ _n ∈ Finset.range (k + 1), 2 ^ k * B *
          ∑ j ∈ Finset.range (k + 1),
            h ^ j * lpNorm (iteratedFDeriv ℝ j u) 2 (volume.restrict s) :=
        Finset.sum_le_sum fun n hn ↦ hsum ▸ (key n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- If the pointwise bound `hⁿ ‖Dⁿ φ‖ ≤ 2ᵏ B ∑_{j ≤ k} hʲ ‖Dʲ u‖` holds for `n ≤ k` and
`Dʲ u ∈ L²` for `j ≤ k`, then the derivatives of `φ` through order `k` are square integrable
and `‖φ‖_{k,h} ≤ (k + 1) 2ᵏ B ‖u‖_{k,h}`. -/
private theorem memLp_and_semiclassicalSobolevNorm_le_of_le {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {u : E → G} {φ : E → G'}
    (hφ : ContDiff ℝ k φ) (hum : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i u) 2) (hh : 0 < h)
    (hB0 : 0 ≤ B)
    (hle : ∀ n ≤ k, ∀ x, h ^ n * ‖iteratedFDeriv ℝ n φ x‖ ≤
      2 ^ k * B * ∑ j ∈ Finset.range (k + 1), h ^ j * ‖iteratedFDeriv ℝ j u x‖) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i φ) 2) ∧
      semiclassicalSobolevNorm k h φ ≤ (k + 1) * 2 ^ k * B * semiclassicalSobolevNorm k h u := by
  simpa using memLp_and_semiclassicalSobolevNorm_le_of_le_on nullMeasurableSet_univ hφ
    (by simpa only [Measure.restrict_univ] using hum) hh hB0
    (fun _ _ x hx ↦ absurd (Set.mem_univ x) hx) hle

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {g : E → 𝕜} {f : E → F}

/-- **Multipliers supported in a set.** Let `g` be a scalar function of class `Cᵏ` with
`hⁱ ‖Dⁱ g‖ ≤ B` everywhere for `i ≤ k`, whose topological support lies in a null measurable set `s`,
such as a cutoff equal to zero off a ball. For `h > 0` and `f` of class `Cᵏ` with `Dⁱ f ∈ L²(s)`
for `i ≤ k`, the derivatives of `g • f` through order `k` are square integrable and

`‖g • f‖_{k,h} ≤ (k + 1) 2ᵏ B ‖f‖_{k,h,s}`.

Only the derivatives of `f` on `s` enter: `f` need not be square integrable off `s`. -/
theorem semiclassicalSobolevNorm_smul_le_of_le_left_of_tsupport_subset {s : Set E}
    (hs : NullMeasurableSet s) (hgs : tsupport g ⊆ s) (hg : ContDiff ℝ k g) (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict s)) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ g y • f y) 2) ∧
      semiclassicalSobolevNorm k h (fun y ↦ g y • f y) ≤
        (k + 1) * 2 ^ k * B * semiclassicalSobolevNormOn k h s f :=
  memLp_and_semiclassicalSobolevNorm_le_of_le_on hs (hg.smul hf) hfm hh
    (nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hB 0)
    (fun n _ _x hx ↦ Function.notMem_support.1 fun hx' ↦
      hx (hgs (tsupport_smul_subset_left g f (support_iteratedFDeriv_subset n hx'))))
    fun _n hn ↦ hg.pow_mul_norm_iteratedFDeriv_smul_le_of_le_left hf hh.le hB hn

/-- **Multipliers with semiclassical `Cᵏ` bounds.** Let `g` be a scalar function of class `Cᵏ`
with `hⁱ ‖Dⁱ g‖ ≤ B` everywhere for `i ≤ k`, such as a gauge transformation or a cutoff varying on
the scale `h`. For `h > 0` and `f` of class `Cᵏ` with square-integrable derivatives through
order `k`, the derivatives of `g • f` through order `k` are square integrable and

`‖g • f‖_{k,h} ≤ (k + 1) 2ᵏ B ‖f‖_{k,h}`.

The constant depends only on `k` and `B`, not on `h`, the dimension or the target. -/
theorem semiclassicalSobolevNorm_smul_le_of_le_left (hg : ContDiff ℝ k g) (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ g y • f y) 2) ∧
      semiclassicalSobolevNorm k h (fun y ↦ g y • f y) ≤
        (k + 1) * 2 ^ k * B * semiclassicalSobolevNorm k h f := by
  simpa using semiclassicalSobolevNorm_smul_le_of_le_left_of_tsupport_subset nullMeasurableSet_univ
    (Set.subset_univ _) hg hf (by simpa only [Measure.restrict_univ] using hfm) hh hB

/-- **Multiplication by a function with semiclassical `Cᵏ` bounds.** Let `f` be of class `Cᵏ` with
`hⁱ ‖Dⁱ f‖ ≤ B` everywhere for `i ≤ k`. For `h > 0` and a scalar function `g` of class `Cᵏ` with
square-integrable derivatives through order `k`, the derivatives of `g • f` through order `k` are
square integrable and `‖g • f‖_{k,h} ≤ (k + 1) 2ᵏ B ‖g‖_{k,h}`. -/
theorem semiclassicalSobolevNorm_smul_le_of_le_right (hg : ContDiff ℝ k g) (hf : ContDiff ℝ k f)
    (hgm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ g y • f y) 2) ∧
      semiclassicalSobolevNorm k h (fun y ↦ g y • f y) ≤
        (k + 1) * 2 ^ k * B * semiclassicalSobolevNorm k h g :=
  memLp_and_semiclassicalSobolevNorm_le_of_le (hg.smul hf) hgm hh
    (nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hB 0)
    fun _n hn ↦ hg.pow_mul_norm_iteratedFDeriv_smul_le_of_le_right hf hh.le hB hn

/-- **Operator-valued multipliers with semiclassical `Cᵏ` bounds.** Let `A : E → F →L[ℝ] G` be of
class `Cᵏ` with `hⁱ ‖Dⁱ A‖ ≤ B` everywhere for `i ≤ k`, such as a change of frame of a vector
bundle varying on the scale `h`. For `h > 0` and `f` of class `Cᵏ` with square-integrable
derivatives through order `k`, the derivatives of `y ↦ A y (f y)` through order `k` are square
integrable and

`‖A f‖_{k,h} ≤ (k + 1) 2ᵏ B ‖f‖_{k,h}`.

The constant depends only on `k` and `B`, not on `h`, the dimension or the spaces. -/
theorem semiclassicalSobolevNorm_clm_apply_le_of_le_left {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {A : E → F →L[ℝ] G} {f : E → F} (hA : ContDiff ℝ k A)
    (hf : ContDiff ℝ k f) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i A x‖ ≤ B) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ A y (f y)) 2) ∧
      semiclassicalSobolevNorm k h (fun y ↦ A y (f y)) ≤
        (k + 1) * 2 ^ k * B * semiclassicalSobolevNorm k h f :=
  memLp_and_semiclassicalSobolevNorm_le_of_le (hA.clm_apply hf) hfm hh
    (nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hB 0)
    fun _n hn ↦ hA.pow_mul_norm_iteratedFDeriv_clm_apply_le_of_le_left hf hh.le hB hn

/-- **Bilinear products with one factor under semiclassical `Cᵏ` bounds.** Let
`L : F' →L[ℝ] F →L[ℝ] G` be a continuous bilinear map and `g : E → F'` of class `Cᵏ` with
`hⁱ ‖Dⁱ g‖ ≤ B` everywhere for `i ≤ k`, such as a background field varying on the scale `h`. For
`h > 0` and `f` of class `Cᵏ` with square-integrable derivatives through order `k`, the
derivatives of `y ↦ L (g y) (f y)` through order `k` are square integrable and

`‖L (g, f)‖_{k,h} ≤ (k + 1) 2ᵏ ‖L‖ B ‖f‖_{k,h}`.

This is `TauCeti.semiclassicalSobolevNorm_clm_apply_le_of_le_left` for the multiplier
`y ↦ L (g y)`. -/
theorem semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left {F' G : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F' →L[ℝ] F →L[ℝ] G) {g : E → F'} {f : E → F} (hg : ContDiff ℝ k g)
    (hf : ContDiff ℝ k f) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ L (g y) (f y)) 2) ∧
      semiclassicalSobolevNorm k h (fun y ↦ L (g y) (f y)) ≤
        (k + 1) * 2 ^ k * (‖L‖ * B) * semiclassicalSobolevNorm k h f :=
  semiclassicalSobolevNorm_clm_apply_le_of_le_left (A := fun y ↦ L (g y)) (L.contDiff.comp hg) hf
    hfm hh fun i hi x ↦ by
      calc h ^ i * ‖iteratedFDeriv ℝ i (L ∘ g) x‖
          ≤ h ^ i * (‖L‖ * ‖iteratedFDeriv ℝ i g x‖) :=
            mul_le_mul_of_nonneg_left
              (L.norm_iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast hi))
              (pow_nonneg hh.le i)
        _ = ‖L‖ * (h ^ i * ‖iteratedFDeriv ℝ i g x‖) := by ring
        _ ≤ ‖L‖ * B := mul_le_mul_of_nonneg_left (hB i hi x) (norm_nonneg L)

/-- `TauCeti.semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left` with the constant
`(k + 1) 2ᵏ ‖L‖` hidden, uniformly in the scale `h`, the bound `B` and the two factors, together
with the regularity of the product: `‖L (g, f)‖_{k,h} ≤ C B ‖f‖_{k,h}`. -/
theorem exists_semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left {F' G : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F' →L[ℝ] F →L[ℝ] G) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h B : ℝ, 0 < h → ∀ (g : E → F') (f : E → F), ContDiff ℝ k g →
      ContDiff ℝ k f → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ B) →
      ContDiff ℝ k (fun y ↦ L (g y) (f y)) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ L (g y) (f y)) 2) ∧
        semiclassicalSobolevNorm k h (fun y ↦ L (g y) (f y)) ≤
          C * B * semiclassicalSobolevNorm k h f := by
  refine ⟨(k + 1) * 2 ^ k * ‖L‖, by positivity, fun h B hh g f hg hf hfm hB ↦ ?_⟩
  obtain ⟨hm, hle⟩ := semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left L hg hf hfm hh hB
  exact ⟨(L.contDiff.comp hg).clm_apply hf, hm, hle.trans_eq (by ring)⟩

end Multiplier

/-! ### Bilinear maps -/

section Bilinear

/-- **First-order operators with constant coefficients.** For a continuous linear map
`T : (E →L[ℝ] F) →L[ℝ] G`, such as a divergence, an exterior derivative or a Dirac operator with
constant symbol, `f` of class `Cᵏ⁺¹` with square-integrable derivatives through order `k + 1` and
`h ≥ 0`, the derivatives of `y ↦ T (D f y)` through order `k` are square integrable and

`h ‖T ∘ Df‖_{k,h} ≤ ‖T‖ ‖f‖_{k+1,h}`:

the operator `h T D` is bounded from order `k + 1` to order `k`, uniformly in `h`
(`TauCeti.mul_semiclassicalSobolevNorm_fderiv_le`). -/
theorem mul_semiclassicalSobolevNorm_clm_comp_fderiv_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (T : (E →L[ℝ] F) →L[ℝ] G) {k : ℕ} {f : E → F} (hf : ContDiff ℝ (k + 1) f)
    (hfm : ∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i f) 2) {h : ℝ} (hh : 0 ≤ h) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ T (fderiv ℝ f y)) 2) ∧
      h * semiclassicalSobolevNorm k h (fun y ↦ T (fderiv ℝ f y)) ≤
        ‖T‖ * semiclassicalSobolevNorm (k + 1) h f := by
  have hD : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  obtain ⟨hm, hle⟩ := semiclassicalSobolevNorm_clm_comp_le T hD
    (fun i hi ↦ memLp_iteratedFDeriv_fderiv_iff.2 (hfm (i + 1) (by omega))) hh
  refine ⟨hm, ?_⟩
  calc h * semiclassicalSobolevNorm k h (T ∘ fderiv ℝ f)
      ≤ h * (‖T‖ * semiclassicalSobolevNorm k h (fderiv ℝ f)) := mul_le_mul_of_nonneg_left hle hh
    _ = ‖T‖ * (h * semiclassicalSobolevNorm k h (fderiv ℝ f)) := by ring
    _ ≤ ‖T‖ * semiclassicalSobolevNorm (k + 1) h f :=
        mul_le_mul_of_nonneg_left (mul_semiclassicalSobolevNorm_fderiv_le hh) (norm_nonneg T)

/-- `TauCeti.mul_semiclassicalSobolevNorm_clm_comp_fderiv_le` with the constant `‖T‖` hidden,
uniformly in the scale `h` and the field, together with the regularity of `y ↦ T (D f y)`:
`h ‖T ∘ Df‖_{k,h} ≤ C ‖f‖_{k+1,h}`. -/
theorem exists_mul_semiclassicalSobolevNorm_clm_comp_fderiv_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (T : (E →L[ℝ] F) →L[ℝ] G) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → ∀ f : E → F, ContDiff ℝ (k + 1) f →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i f) 2) →
      ContDiff ℝ k (fun y ↦ T (fderiv ℝ f y)) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ T (fderiv ℝ f y)) 2) ∧
        h * semiclassicalSobolevNorm k h (fun y ↦ T (fderiv ℝ f y)) ≤
          C * semiclassicalSobolevNorm (k + 1) h f :=
  ⟨‖T‖, norm_nonneg T, fun _ hh _ hf hfm ↦
    have hT := mul_semiclassicalSobolevNorm_clm_comp_fderiv_le T hf hfm hh
    ⟨T.contDiff.comp (hf.fderiv_right le_rfl), hT.1, hT.2⟩⟩

/-- **A weighted first-order operator plus a multiplication.** Let `T : (E →L[ℝ] F) →L[ℝ] G` be a
first-order operator with constant coefficients and `L : F' →L[ℝ] F'' →L[ℝ] G` a continuous
bilinear map. There is `C ≥ 0` such that for `h > 0`, `f` of class `Cᵏ⁺¹` with square-integrable
derivatives through order `k + 1`, `g` of class `Cᵏ` with `hⁱ ‖Dⁱ g‖ ≤ B` everywhere for `i ≤ k`,
and `u` of class `Cᵏ` with square-integrable derivatives through order `k`, the field
`h² T (D f) + L (g, u)` is of class `Cᵏ` with square-integrable derivatives through order `k` and

`‖h² T (D f) + L (g, u)‖_{k,h} ≤ C (h ‖f‖_{k+1,h} + ‖u‖_{k,h})`.

The weight `h²` absorbs the factor `h⁻¹` that the derivative costs
(`TauCeti.mul_semiclassicalSobolevNorm_clm_comp_fderiv_le`), and the multiplication is bounded by
`TauCeti.semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left`. -/
theorem exists_semiclassicalSobolevNorm_sq_smul_clm_comp_fderiv_add_clm_apply_apply_le
    {F' F'' G : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] [NormedAddCommGroup G] [NormedSpace ℝ G] (T : (E →L[ℝ] F) →L[ℝ] G)
    (L : F' →L[ℝ] F'' →L[ℝ] G) (k : ℕ) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (f : E → F) (g : E → F') (u : E → F''), ContDiff ℝ k g →
      (∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ B) →
      ContDiff ℝ (k + 1) f → ContDiff ℝ k u → (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i f) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i u) 2) →
      ContDiff ℝ k ((h ^ 2 • fun y ↦ T (fderiv ℝ f y)) + fun y ↦ L (g y) (u y)) ∧
      (∀ i ≤ k, MemLp
        (iteratedFDeriv ℝ i ((h ^ 2 • fun y ↦ T (fderiv ℝ f y)) + fun y ↦ L (g y) (u y))) 2) ∧
        semiclassicalSobolevNorm k h ((h ^ 2 • fun y ↦ T (fderiv ℝ f y)) + fun y ↦ L (g y) (u y)) ≤
          C * (h * semiclassicalSobolevNorm (k + 1) h f + semiclassicalSobolevNorm k h u) := by
  obtain ⟨C₁, hC₁, hD⟩ := exists_mul_semiclassicalSobolevNorm_clm_comp_fderiv_le T k
  obtain ⟨C₂, hC₂, hP⟩ := exists_semiclassicalSobolevNorm_clm_apply_apply_le_of_le_left (E := E) L k
  refine ⟨C₁ + C₂ * |B|, by positivity, fun h hh f g u hg hgB hf hu hfm hum ↦ ?_⟩
  have hB := nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hgB 0
  obtain ⟨hDc, hDm, hDle⟩ := hD h hh.le f hf hfm
  obtain ⟨hPc, hPm, hPle⟩ := hP h B hh g u hg hu hum hgB
  have hDle' : semiclassicalSobolevNorm k h (h ^ 2 • fun y ↦ T (fderiv ℝ f y)) ≤
      h * (C₁ * semiclassicalSobolevNorm (k + 1) h f) := by
    rw [semiclassicalSobolevNorm_const_smul, abs_of_nonneg (sq_nonneg h), sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hDle hh.le
  obtain ⟨h₁, h₂, h₃⟩ := semiclassicalSobolevNorm_add_le_of_le hh.le (hDc.const_smul _)
    (fun i hi ↦ (hDm i hi).iteratedFDeriv_const_smul _) hDle' hPc hPm hPle
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  have hf0 := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg (k + 1) hh.le f)
  have hu0 := semiclassicalSobolevNorm_nonneg k hh.le u
  rw [abs_of_nonneg hB, add_mul, mul_add, mul_add]
  calc h * (C₁ * semiclassicalSobolevNorm (k + 1) h f) + C₂ * B * semiclassicalSobolevNorm k h u
      = C₁ * (h * semiclassicalSobolevNorm (k + 1) h f) +
          C₂ * B * semiclassicalSobolevNorm k h u := by ring
    _ ≤ _ := by
        have := mul_nonneg hC₁ hu0
        have := mul_nonneg (mul_nonneg hC₂ hB) hf0
        linarith

/-- **Fields with values in a submodule.** For a field `f` with values in a submodule `p` of `F`,
of class `Cᵏ` with square-integrable derivatives through order `k`, and `h ≥ 0`, the field read in
`F` is of class `Cᵏ` with square-integrable derivatives through order `k` and has at most the
semiclassical norm of `f`. -/
theorem semiclassicalSobolevNorm_coe_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {p : Submodule 𝕜 F} {k : ℕ}
    {h : ℝ} {f : E → p} (hf : ContDiff ℝ k f) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2)
    (hh : 0 ≤ h) :
    ContDiff ℝ k (fun y ↦ (f y : F)) ∧ (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ (f y : F)) 2) ∧
      semiclassicalSobolevNorm k h (fun y ↦ (f y : F)) ≤ semiclassicalSobolevNorm k h f := by
  set S := p.subtypeL.restrictScalars ℝ
  obtain ⟨hm, hle⟩ := semiclassicalSobolevNorm_clm_comp_le S hf hfm hh
  have hS : ‖S‖ ≤ 1 :=
    (ContinuousLinearMap.norm_restrictScalars _).trans_le (Submodule.norm_subtypeL_le _)
  exact ⟨S.contDiff.comp hf, hm, hle.trans (mul_le_of_le_one_left
    (semiclassicalSobolevNorm_nonneg k hh f) hS)⟩

/-- **Pairing two fields.** For `f` and `g` of class `Cᵏ` with square-integrable derivatives
through order `k` and `h ≥ 0`, the derivatives of `y ↦ (f y, g y)` through order `k` are square
integrable and `‖(f, g)‖_{k,h} ≤ ‖f‖_{k,h} + ‖g‖_{k,h}`. -/
theorem semiclassicalSobolevNorm_prodMk_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {h : ℝ} {f : E → F} {g : E → G} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hgm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2)
    (hh : 0 ≤ h) :
    (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ (f y, g y)) 2) ∧
      semiclassicalSobolevNorm k h (fun y ↦ (f y, g y)) ≤
        semiclassicalSobolevNorm k h f + semiclassicalSobolevNorm k h g := by
  set J₁ := ContinuousLinearMap.inl ℝ F G
  set J₂ := ContinuousLinearMap.inr ℝ F G
  have hfun : (fun y ↦ (f y, g y)) = J₁ ∘ f + J₂ ∘ g := by
    funext y
    simp [J₁, J₂]
  obtain ⟨h₁m, h₁⟩ := semiclassicalSobolevNorm_clm_comp_le J₁ hf hfm hh
  obtain ⟨h₂m, h₂⟩ := semiclassicalSobolevNorm_clm_comp_le J₂ hg hgm hh
  obtain ⟨-, hm, hle⟩ := semiclassicalSobolevNorm_add_le_of_le hh (J₁.contDiff.comp hf) h₁m
    (h₁.trans (mul_le_of_le_one_left (semiclassicalSobolevNorm_nonneg k hh f)
      (ContinuousLinearMap.norm_inl_le_one ℝ F G)))
    (J₂.contDiff.comp hg) h₂m
    (h₂.trans (mul_le_of_le_one_left (semiclassicalSobolevNorm_nonneg k hh g)
      (ContinuousLinearMap.norm_inr_le_one ℝ F G)))
  rw [hfun]
  exact ⟨hm, hle⟩

/-- One term of the expansion of a bilinear product in bases: if the scalar algebra estimate
holds with the constant `C₀`, then `y ↦ (a (f y) b (g y)) • w` for fixed linear functionals `a`
and `b` and a fixed vector `w` satisfies
`‖(a f) (b g) • w‖_{k,h} ≤ ‖w‖ C₀ ‖a‖ ‖f‖_{k,h} ‖b‖ ‖g‖_{k,h}`. -/
private theorem term_semiclassicalSobolevNorm_le {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hmul : ∀ h : ℝ, 0 < h → ∀ f g : E → ℝ, ContDiff ℝ k f → ContDiff ℝ k g →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (f * g)) 2) ∧
        semiclassicalSobolevNorm k h (f * g) ≤
          C₀ * semiclassicalSobolevNorm k h f * semiclassicalSobolevNorm k h g)
    (h : ℝ) (hh : 0 < h) (a : F →L[ℝ] ℝ) (b : G →L[ℝ] ℝ) (w : H) {f : E → F} {g : E → G}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2)
    (hgm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) :
    ContDiff ℝ k (ContinuousLinearMap.toSpanSingleton ℝ w ∘ ((a ∘ f) * (b ∘ g))) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i
        (ContinuousLinearMap.toSpanSingleton ℝ w ∘ ((a ∘ f) * (b ∘ g)))) 2) ∧
      semiclassicalSobolevNorm k h (ContinuousLinearMap.toSpanSingleton ℝ w ∘ ((a ∘ f) * (b ∘ g)))
        ≤ ‖w‖ * (C₀ * (‖a‖ * semiclassicalSobolevNorm k h f) *
          (‖b‖ * semiclassicalSobolevNorm k h g)) := by
  have hf' := semiclassicalSobolevNorm_clm_comp_le a hf hfm hh.le
  have hg' := semiclassicalSobolevNorm_clm_comp_le b hg hgm hh.le
  have hfc : ContDiff ℝ k (a ∘ f) := a.contDiff.comp hf
  have hgc : ContDiff ℝ k (b ∘ g) := b.contDiff.comp hg
  obtain ⟨hφm, hφ⟩ := hmul h hh _ _ hfc hgc hf'.1 hg'.1
  obtain ⟨hTm, hTn⟩ := semiclassicalSobolevNorm_clm_comp_le
    (ContinuousLinearMap.toSpanSingleton ℝ w) (hfc.mul hgc) hφm hh.le
  refine ⟨(ContinuousLinearMap.contDiff _).comp (hfc.mul hgc), hTm, hTn.trans ?_⟩
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  have hf₀ := semiclassicalSobolevNorm_nonneg k hh.le f
  have hgc₀ := semiclassicalSobolevNorm_nonneg k hh.le (b ∘ g)
  exact mul_le_mul_of_nonneg_left (hφ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf'.2 hC₀)
    hg'.2 hgc₀ (mul_nonneg hC₀ (mul_nonneg (norm_nonneg _) hf₀)))) (norm_nonneg w)

/-- **The algebra estimate for bilinear products, uniformly in the scale.** Let `F` and `G` be
finite-dimensional. If `2k > dim E`, there is a constant `C ≥ 0` such that for every `h > 0`,
every continuous bilinear map `L : F →L[ℝ] G →L[ℝ] H` and all functions `f : E → F` and
`g : E → G` of class `Cᵏ` with square-integrable derivatives through order `k`, the derivatives
of `x ↦ L (f x) (g x)` through order `k` are square integrable and

`‖L (f, g)‖_{k,h} ≤ C ‖L‖ ‖f‖_{k,h} ‖g‖_{k,h}`.

This is the form in which quadratic nonlinearities, such as Clifford multiplication of a spinor
by a connection form or the quadratic map of a spinor, are controlled at the microscopic scale.
The constant depends on `E`, `F`, `G` and `k`, but not on `h`, `L`, `f` or `g`. -/
theorem exists_semiclassicalSobolevNorm_bilinear_le {k : ℕ} (hk : finrank ℝ E < 2 * k)
    (G H : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (L : F →L[ℝ] G →L[ℝ] H) (f : E → F) (g : E → G),
      ContDiff ℝ k f → ContDiff ℝ k g →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun x ↦ L (f x) (g x)) 2) ∧
        semiclassicalSobolevNorm k h (fun x ↦ L (f x) (g x)) ≤
          C * ‖L‖ * semiclassicalSobolevNorm k h f * semiclassicalSobolevNorm k h g := by
  obtain ⟨C₀, hC₀, hmul⟩ := exists_semiclassicalSobolevNorm_mul_le (E := E) hk
  -- Expand `f` and `g` in bases `(uᵢ)` and `(vⱼ)` with coordinate functionals `cuᵢ` and `cvⱼ`:
  -- `L (f, g) = ∑ᵢⱼ (cuᵢ f) (cvⱼ g) • L (uᵢ, vⱼ)`, with each coefficient controlled by the scalar
  -- algebra estimate.
  obtain ⟨n, ⟨u⟩⟩ : ∃ n : ℕ, Nonempty (Basis (Fin n) ℝ F) := ⟨_, ⟨Module.finBasis ℝ F⟩⟩
  obtain ⟨m, ⟨v⟩⟩ : ∃ m : ℕ, Nonempty (Basis (Fin m) ℝ G) := ⟨_, ⟨Module.finBasis ℝ G⟩⟩
  obtain ⟨cu, hcu⟩ : ∃ cu : Fin n → F →L[ℝ] ℝ, ∀ i y, cu i y = u.repr y i :=
    ⟨fun i ↦ LinearMap.toContinuousLinearMap (u.coord i), fun _ _ ↦ rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : Fin m → G →L[ℝ] ℝ, ∀ j y, cv j y = v.repr y j :=
    ⟨fun j ↦ LinearMap.toContinuousLinearMap (v.coord j), fun _ _ ↦ rfl⟩
  refine ⟨C₀ * ∑ p : Fin n × Fin m, ‖u p.1‖ * ‖v p.2‖ * (‖cu p.1‖ * ‖cv p.2‖), by positivity,
    fun h hh L f g hf hg hfm hgm ↦ ?_⟩
  -- The term of index `p = (i, j)`.
  let T : Fin n × Fin m → E → H := fun p ↦
    ContinuousLinearMap.toSpanSingleton ℝ (L (u p.1) (v p.2)) ∘ ((cu p.1 ∘ f) * (cv p.2 ∘ g))
  have hexp : (fun x ↦ L (f x) (g x)) = fun x ↦ ∑ p, T p x := by
    funext x
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [← u.sum_repr (f x), ← v.sum_repr (g x)]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [T, Function.comp_apply, Pi.mul_apply, ContinuousLinearMap.toSpanSingleton_apply,
      hcu, hcv, mul_comm]
  -- Each term is controlled by the scalar estimate and composition with linear maps.
  have hf₀ := semiclassicalSobolevNorm_nonneg k hh.le f
  have hg₀ := semiclassicalSobolevNorm_nonneg k hh.le g
  have hT (p : Fin n × Fin m) : ContDiff ℝ k (T p) ∧
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (T p)) 2) ∧
        semiclassicalSobolevNorm k h (T p) ≤ ‖L‖ * (‖u p.1‖ * ‖v p.2‖) *
          (C₀ * (‖cu p.1‖ * semiclassicalSobolevNorm k h f) *
            (‖cv p.2‖ * semiclassicalSobolevNorm k h g)) := by
    obtain ⟨h₁, h₂, h₃⟩ := term_semiclassicalSobolevNorm_le hC₀ hmul h hh (cu p.1) (cv p.2)
      (L (u p.1) (v p.2)) hf hg hfm hgm
    exact ⟨h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_right
      ((L.le_opNorm₂ _ _).trans_eq (mul_assoc _ _ _)) (by positivity))⟩
  clear_value T
  rw [hexp]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [iteratedFDeriv_sum (f := T) (u := Finset.univ) fun p _ ↦
      (hT p).1.of_le (by exact_mod_cast hi)]
    exact memLp_finsetSum' (f := fun p ↦ iteratedFDeriv ℝ i (T p)) _ fun p _ ↦ (hT p).2.1 i hi
  calc semiclassicalSobolevNorm k h (fun x ↦ ∑ p, T p x)
      ≤ ∑ p, semiclassicalSobolevNorm k h (T p) :=
        semiclassicalSobolevNorm_sum_le _ (fun p _ ↦ (hT p).1) (fun p _ ↦ (hT p).2.1) hh.le
    _ ≤ ∑ p, ‖L‖ * (‖u p.1‖ * ‖v p.2‖) *
          (C₀ * (‖cu p.1‖ * semiclassicalSobolevNorm k h f) *
            (‖cv p.2‖ * semiclassicalSobolevNorm k h g)) :=
        Finset.sum_le_sum fun p _ ↦ (hT p).2.2
    _ = C₀ * (∑ p : Fin n × Fin m, ‖u p.1‖ * ‖v p.2‖ * (‖cu p.1‖ * ‖cv p.2‖)) * ‖L‖ *
          semiclassicalSobolevNorm k h f * semiclassicalSobolevNorm k h g := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- The algebra estimate `TauCeti.exists_semiclassicalSobolevNorm_bilinear_le` for one fixed
continuous bilinear map `L`, with its operator norm absorbed into the constant. -/
theorem exists_semiclassicalSobolevNorm_apply_apply_le {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] {k : ℕ} (hk : finrank ℝ E < 2 * k) (L : F →L[ℝ] G →L[ℝ] H) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (f : E → F) (g : E → G), ContDiff ℝ k f → ContDiff ℝ k g →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun x ↦ L (f x) (g x)) 2) ∧
        semiclassicalSobolevNorm k h (fun x ↦ L (f x) (g x)) ≤
          C * semiclassicalSobolevNorm k h f * semiclassicalSobolevNorm k h g := by
  obtain ⟨C, hC, hB⟩ := exists_semiclassicalSobolevNorm_bilinear_le (F := F) hk G H
  exact ⟨C * ‖L‖, by positivity, fun h hh f g hf hg hfm hgm ↦ hB h hh L f g hf hg hfm hgm⟩

end Bilinear

end TauCeti
