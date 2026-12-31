/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.MeasureTheory.Group.NormBall
public import TauCeti.MeasureTheory.Integral.Lebesgue.Sublevel.Growth
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Topology.Algebra.Group.Units

/-!
# Norm balls in groups of matrices: polynomial volume growth and integrable inverse powers

Let `ν` be a left-invariant measure on a group `S` and `j : S →* Eˣ` a homomorphism to the units
of a finite-dimensional real normed algebra `E` of dimension `d`. For `y ∈ Eˣ`, the points `s`
where `‖y * j s‖ ≤ R` and `‖(y * j s)⁻¹‖ ≤ R'` have measure at most `(1 + 2 R R' / ε) ^ d` times
the measure of the ball `B = {s | ‖j s - 1‖ ≤ ε}`, for every `ε > 0`. Indeed, the matrices
`y * j s` of these points lie in the ball of radius `R` of `E`, so a volume count gives an
`ε / R'`-net of them with at most `(1 + 2 R R' / ε) ^ d` points `y * j k`; if `y * j s` lies within
`ε / R'` of `y * j k`, then

`j (k⁻¹ s) - 1 = (y * j k)⁻¹ * (y * j s - y * j k)`

has norm at most `ε`, so the left translates `k B` cover the set.
For a right-invariant measure the same bounds hold with `j s * y`.

For the unitary group `unitaryGroupOf J` of a unitary Gram matrix `J`, with the operator norm,
`‖g⁻¹‖ = ‖g‖` and `‖g‖ ≥ 1` (`Matrix.norm_val_inv_of_mem_unitaryGroupOf`,
`Matrix.one_le_norm_val_of_mem_unitaryGroupOf`). Hence the sets `{s | ‖y * j s‖ ≤ R}` have
measure at most `(3 R²) ^ d ν B` for `R ≥ 1` and `ε = 1`, where `d = dim_ℝ M_n(𝕜)`, which is
`2 n²` over `ℂ` and `n²` over `ℝ`. By the layer-cake bound of
`TauCeti.lintegral_ofReal_rpow_neg_le_of_measure_le_rpow`, the lower integral of
`s ↦ ‖y * j s‖ ^ (-A)` is bounded uniformly in `y` for every `A > 2 d`, and likewise for
`s ↦ ‖j s * y‖ ^ (-A)` with a right-invariant measure. For continuous `j` and `B` of finite
measure, these functions are integrable. In particular, for a Haar measure on
`unitaryGroupOf J` itself, such as `U(p, q)` with
`J = diag(1, …, 1, -1, …, -1)`, every inverse power `‖g‖ ^ (-A)` with `A > 2 d` of the operator
norm is integrable. The threshold `2 d` comes from the crude covering argument and is not sharp.
Writing `(2 / ‖j s‖) ^ c = 2 ^ c ‖j s‖ ^ (-c)` turns the bounds with `y = 1` into a bound on the
Bochner integral of `(2 / ‖j s‖) ^ c` for integers `c > 2 d` under either invariance hypothesis.

## Main results

* `MeasureTheory.measure_setOf_norm_le_and_norm_inv_le_le`: the covering bound for a homomorphism
  to the units of a finite-dimensional normed algebra.
* `Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le`: for a unitary Gram matrix `J`,
  `ν {s | ‖y * j s‖ ≤ R} ≤ (1 + 2 R² / ε) ^ d * ν {s | ‖j s - 1‖ ≤ ε}`.
* `Matrix.unitaryGroupOf.lintegral_norm_mul_rpow_neg_le`: for `A > 2 d`,
  `∫⁻ ‖y * j s‖ ^ (-A) ∂ν ≤ 3 ^ d A / (A - 2 d) * ν {s | ‖j s - 1‖ ≤ 1}`.
* `Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le_of_isMulRightInvariant` and
  `Matrix.unitaryGroupOf.lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant`: the
  corresponding right-invariant bounds for `j s * y`.
* `Matrix.unitaryGroupOf.integrable_and_integral_norm_mul_rpow_neg_le`: if the translated norm is
  a.e. measurable and `B` has finite measure, the inverse power is integrable and the same bound
  holds for its real integral.
* `Matrix.unitaryGroupOf.integrable_and_integral_rpow_mul_norm_le_of_decay`: a kernel with
  a.e. measurable norm, bounded a.e. by `C ‖y j s‖ ^ (-a)`, has an integrable `‖y j s‖ ^ k`-weighted
  absolute moment, with the same kind of bound, when `a - k > 2 d`.
* `Matrix.unitaryGroupOf.integrable_norm_mul_rpow_neg` and
  `Matrix.unitaryGroupOf.integrable_norm_mul_rpow_neg_of_isMulRightInvariant`: integrability of
  inverse norm powers for continuous `j` when the ball `{s | ‖j s - 1‖ ≤ 1}` has finite measure.
* `Matrix.unitaryGroupOf.integral_div_norm_pow_le` and
  `Matrix.unitaryGroupOf.integral_div_norm_pow_le_of_isMulRightInvariant`: for an integer
  `c > 2 d`, `∫ (2 / ‖j s‖) ^ c ∂ν ≤ 2 ^ c 3 ^ d c / (c - 2 d) * ν.real {s | ‖j s - 1‖ ≤ 1}`
  under left and right invariance, respectively.
* `Matrix.unitaryGroupOf.integrable_div_norm_pow` and
  `Matrix.unitaryGroupOf.integrable_div_norm_pow_of_isMulRightInvariant`: if that ball has finite
  measure, `s ↦ (2 / ‖j s‖) ^ c` is integrable, for left invariance with an a.e. measurable norm
  or for right invariance with continuous `j`.
* `Matrix.unitaryGroupOf.integrable_norm_rpow_neg`: for a left-invariant measure on
  `unitaryGroupOf J` that is finite on compact sets, `g ↦ ‖g‖ ^ (-A)` is integrable for `A > 2 d`.
* `MeasureTheory.Measure.integrable_of_norm_mul_rpow_le`: for such a measure, an a.e. strongly
  measurable `f` with `‖f g‖ * ‖g‖ ^ A` bounded a.e. is integrable for `A > 2 d`.
* `Matrix.unitaryGroupOf.exists_le_mul_measure_setOf_norm_sub_one_le`: conversely, for a
  left-invariant measure positive on open sets, the ball `{u | ‖u - 1‖ ≤ D⁻¹}` has measure at least
  a positive constant times `(9 D) ^ (-d)` for `D ≥ 1`.

## Provenance

`MeasureTheory.measure_setOf_norm_le_and_norm_inv_le_le`,
`Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le`,
`Matrix.unitaryGroupOf.lintegral_norm_mul_rpow_neg_le`,
`Matrix.unitaryGroupOf.integrable_norm_mul_rpow_neg` and
`Matrix.unitaryGroupOf.integrable_norm_rpow_neg` are adapted from
`New.DiscreteSeries.measure_ball_le_covering`, `New.DiscreteSeries.integral_decay_le`,
`New.DiscreteSeries.lintegral_decay_le` and `New.DiscreteSeries.measure_ball_ne_top_of_isProperMap`
(file `src/Lib/DiscreteSeries/Haar/TotalMass.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The source
treats right-invariant measures, Hermitian involutions `J` and natural exponents `c > 8 n²`, and
counts a maximal separated family. Here the measure may be left- or right-invariant and `J`
may be any unitary matrix. The covering bound is stated for units of any finite-dimensional
normed algebra. The net comes from the volumetric covering bound
`TauCeti.exists_finset_isCover_of_subset_closedBall`, and the exponent is any real `A > 2 d`
(`A > 4 n²` over `ℂ`).

`MeasureTheory.Measure.integrable_of_norm_mul_rpow_le` generalizes the integrability argument of
`New.HCParam.HasLargeGap.integrable_mul_norm_pow` in
`src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean, Copyright 2026 Anthropic, PBC).

The one-place majorants in `Matrix.unitaryGroupOf.integral_div_norm_pow_le` and
`Matrix.unitaryGroupOf.integrable_and_integral_rpow_mul_norm_le_of_decay` follow the factor bound in
`New.Exchange.integral_typeKernelMajorant_le`. The weight absorption in the latter follows the step
`integrand_le` in `New.Exchange.norm_le_half_of_le_firstMinimum`. Both sources are in
[grh-lean, `New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean` at `72fead1`][reference]
(Apache 2.0, Copyright 2026 Anthropic, PBC). The weighted moment bound ports the approach of
@sqrt-of-2, [Tau Ceti PR #50924](https://github.com/TauCetiProject/TauCeti/pull/50924).

[reference]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018), §4.2 (the
  volumetric bound on nets).
-/

public section

open MeasureTheory Module
open scoped ENNReal Matrix.Norms.L2Operator

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}

section Covering

variable {S : Type*} [Group S] [MeasurableSpace S] [MeasurableMul S]

/-- **Polynomial covering bound in `unitaryGroupOf J`.** Let `J` be a unitary matrix, `ν` a
left-invariant measure on a group `S`, `j : S →* unitaryGroupOf J` and `y ∈ unitaryGroupOf J`.
For `ε > 0`, the set where `‖y * j s‖ ≤ R` in the operator norm has measure at most
`(1 + 2 R² / ε) ^ d` times the measure of the ball where `‖j s - 1‖ ≤ ε`, where `d` is the real
dimension of the matrices. -/
theorem measure_setOf_norm_mul_le_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    {ε R : ℝ} (hε : 0 < ε) :
    ν {s | ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 2 * R ^ 2 / ε) ^ finrank ℝ (Matrix n n 𝕜)) *
        ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ ε} := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hinv (s : S) := norm_val_inv_of_mem_unitaryGroupOf hJ (y * j s).property
  simpa only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, ← Subgroup.coe_mul,
    hinv, and_self, sq, ← mul_assoc] using
    measure_setOf_norm_le_and_norm_inv_le_le ν
      ((unitaryGroupOf J).subtype.comp j) (y : GL n 𝕜) (R := R) (R' := R) hε

/-- The polynomial covering bound for the right translates `j s * y` under a right-invariant
measure. -/
theorem measure_setOf_norm_mul_le_le_of_isMulRightInvariant (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    {ε R : ℝ} (hε : 0 < ε) :
    ν {s | ‖(((j s * y : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 2 * R ^ 2 / ε) ^ finrank ℝ (Matrix n n 𝕜)) *
        ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ ε} := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hinv (s : S) := norm_val_inv_of_mem_unitaryGroupOf hJ (j s * y).property
  simpa only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, ← Subgroup.coe_mul,
    hinv, and_self, sq, ← mul_assoc] using
    measure_setOf_norm_le_and_norm_inv_le_le_of_isMulRightInvariant ν
      ((unitaryGroupOf J).subtype.comp j) (y : GL n 𝕜) (R := R) (R' := R) hε

private theorem normBallFactor_le_rpow (d : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ENNReal.ofReal ((1 + 2 * R ^ 2 / 1) ^ d) ≤
      ENNReal.ofReal (R ^ (2 * d : ℝ)) * ENNReal.ofReal ((3 : ℝ) ^ d) := by
  rw [← ENNReal.ofReal_mul (by positivity), div_one]
  gcongr
  have hexp : (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) := by norm_cast
  rw [hexp, Real.rpow_natCast, pow_mul, ← mul_pow]
  gcongr
  nlinarith [one_le_pow₀ (n := 2) hR]

private theorem lintegral_norm_rpow_neg_le_of_cover
    {α : Type*} [MeasurableSpace α] (ν : Measure α) (hJ : J ∈ unitary (Matrix n n 𝕜))
    (f : α → unitaryGroupOf J) {C : ENNReal}
    (hcover : ∀ R : ℝ, 1 ≤ R → ν {s | ‖((f s : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 2 * R ^ 2 / 1) ^ finrank ℝ (Matrix n n 𝕜)) * C)
    {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    ∫⁻ s, ENNReal.ofReal (‖((f s : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ∂ν ≤
      ENNReal.ofReal (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        C := by
  have hA₀ : 0 < A := lt_of_le_of_lt (by positivity) hA
  cases isEmpty_or_nonempty n
  · simp [Subsingleton.elim (_ : Matrix n n 𝕜) 0, Real.zero_rpow (neg_ne_zero.2 hA₀.ne')]
  refine (TauCeti.lintegral_ofReal_rpow_neg_le_of_measure_le_rpow
    (C := ENNReal.ofReal ((3 : ℝ) ^ finrank ℝ (Matrix n n 𝕜)) * C)
    (.of_forall fun s ↦ one_le_norm_val_of_mem_unitaryGroupOf hJ (f s).property) hA₀ hA
    (fun R hR ↦ (hcover R hR).trans ?_)).trans_eq ?_
  · rw [← mul_assoc]
    exact mul_le_mul_left (normBallFactor_le_rpow _ hR) C
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (A / _), mul_div_assoc]

/-- For a unitary Gram matrix `J`, a right-invariant measure `ν` on a group `S`,
`j : S →* unitaryGroupOf J` and `y : unitaryGroupOf J`, for `A > 2 d`,

`∫⁻ ‖j s * y‖ ^ (-A) ∂ν ≤ 3 ^ d A / (A - 2 d) * ν {s | ‖j s - 1‖ ≤ 1}`,

where `d` is the real matrix dimension. The bound is uniform in `y`. -/
theorem lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    ∫⁻ s, ENNReal.ofReal (‖(((j s * y : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ∂ν ≤
      ENNReal.ofReal (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  exact lintegral_norm_rpow_neg_le_of_cover ν hJ (fun s ↦ j s * y)
    (fun _ _ ↦ measure_setOf_norm_mul_le_le_of_isMulRightInvariant ν hJ j y one_pos) hA

/-- **Inverse powers of the norm on `unitaryGroupOf J`.** Let `J` be a unitary matrix, `ν` a
left-invariant measure on a group `S`, `j : S →* unitaryGroupOf J` and `y : unitaryGroupOf J`.
For a real `A > 2 d`, where `d` is the real dimension of the matrices,

`∫⁻ ‖y * j s‖ ^ (-A) ∂ν ≤ 3 ^ d A / (A - 2 d) * ν {s | ‖j s - 1‖ ≤ 1}`

in the operator norm. The bound does not depend on `y`. -/
theorem lintegral_norm_mul_rpow_neg_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    ∫⁻ s, ENNReal.ofReal (‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ∂ν ≤
      ENNReal.ofReal (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  exact lintegral_norm_rpow_neg_le_of_cover ν hJ (fun s ↦ y * j s)
    (fun _ _ ↦ measure_setOf_norm_mul_le_le ν hJ j y one_pos) hA

/-- For `A > 2 * finrank ℝ (Matrix n n 𝕜)`, the inverse power of the translated matrix operator
norm is integrable if that norm is a.e. measurable and the left-invariant measure `ν` has finite
mass on the pulled-back radius-one ball about the identity. Its integral is bounded by the mass
of that ball times the covering constant, uniformly in the translate. -/
theorem integrable_and_integral_norm_mul_rpow_neg_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (g : unitaryGroupOf J)
    (hj : AEMeasurable (fun r ↦ ‖((g * j r : unitaryGroupOf J) : GL n 𝕜).val‖) ν)
    (hν : ν {r | ‖((j r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    Integrable (fun r ↦ ‖((g * j r : unitaryGroupOf J) : GL n 𝕜).val‖ ^ (-A)) ν ∧
      ∫ r, ‖((g * j r : unitaryGroupOf J) : GL n 𝕜).val‖ ^ (-A) ∂ν ≤
        (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
          ν.real {r | ‖((j r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  have hnonneg : 0 ≤ᵐ[ν] fun r ↦ ‖((g * j r : unitaryGroupOf J) : GL n 𝕜).val‖ ^ (-A) :=
    .of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hle := lintegral_norm_mul_rpow_neg_le ν hJ j g hA
  have hm := (hj.pow_const (-A)).aestronglyMeasurable
  have hlt := hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.lt_top)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnonneg).2 hlt⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hm]
  have hA₀ : 0 < A := lt_of_le_of_lt (by positivity) hA
  have hC : 0 ≤ (3 : ℝ) ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜)) :=
    div_nonneg (by positivity) (sub_pos.mpr hA).le
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν) hle

/-- A kernel whose norm is a.e. measurable and bounded almost everywhere by
`C * ‖y * j s‖ ^ (-a)` has an integrable absolute moment with weight `‖y * j s‖ ^ k` provided
`a - k` exceeds twice the real dimension of the matrices. The moment bound is uniform in the
translating matrix `y`. Instead of continuity of `j`, only a.e. measurability of the translated
norm is required, together with finite mass of the unit ball about `1`. -/
theorem integrable_and_integral_rpow_mul_norm_le_of_decay {E : Type*} [SeminormedAddCommGroup E]
    (μ : Measure S) [μ.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    (hj : AEMeasurable (fun s ↦ ‖((y * j s : unitaryGroupOf J) : GL n 𝕜).val‖) μ)
    (hμ : μ {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    {f : S → E} (hf : AEMeasurable (fun s ↦ ‖f s‖) μ) (C : NNReal) {a k : ℝ}
    (hak : 2 * finrank ℝ (Matrix n n 𝕜) < a - k)
    (hdecay : ∀ᵐ s ∂μ, ‖f s‖ ≤ (C : ℝ) *
      ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-a)) :
    Integrable (fun s ↦
        ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ k * ‖f s‖) μ ∧
      ∫ s, ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ k * ‖f s‖ ∂μ ≤
        (C : ℝ) * (3 ^ finrank ℝ (Matrix n n 𝕜) * (a - k) /
          (a - k - 2 * finrank ℝ (Matrix n n 𝕜))) *
          μ.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  let r (s : S) := ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖
  have hbound : (fun s ↦ r s ^ k * ‖f s‖) ≤ᵐ[μ] fun s ↦ (C : ℝ) * r s ^ (-(a - k)) := by
    filter_upwards [hdecay] with s hs
    calc
      _ ≤ r s ^ k * ((C : ℝ) * r s ^ (-a)) :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add' (norm_nonneg _) (by linarith : k + -a ≠ 0)]
        congr 2
        ring
  obtain ⟨hint₀, hle⟩ := integrable_and_integral_norm_mul_rpow_neg_le μ hJ j y hj hμ hak
  have hmajor := hint₀.const_mul (C : ℝ)
  have hint : Integrable (fun s ↦ r s ^ k * ‖f s‖) μ := by
    refine hmajor.mono' ((hj.pow_const k).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hbound] with s hs
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hint, (integral_mono_ae hint hmajor hbound).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle C.coe_nonneg

/-- The natural-power form of a scaled real inverse power. -/
private theorem div_norm_pow_eq_mul_rpow_neg (r : ℝ) (c : ℕ) :
    (2 / r) ^ c = 2 ^ c * r ^ (-(c : ℝ)) := by
  rw [div_pow, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow, div_eq_mul_inv]

omit [Group S] [MeasurableMul S] in
/-- Convert a lower-integral bound into the natural inverse-power Bochner bound. In the
integrable case the pulled-back unit ball has finite measure; otherwise the integral is zero. -/
private theorem integral_div_norm_pow_le_of_lintegral_le (ν : Measure S) (f : S → GL n 𝕜)
    {c : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hle : ∫⁻ s, ENNReal.ofReal (‖(f s : Matrix n n 𝕜)‖ ^ (-(c : ℝ))) ∂ν ≤
      ENNReal.ofReal K * ν {s | ‖(f s : Matrix n n 𝕜) - 1‖ ≤ 1}) :
    ∫ s, (2 / ‖(f s : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      2 ^ c * K * ν.real {s | ‖(f s : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  by_cases h_int : Integrable (fun s ↦ (2 / ‖(f s : Matrix n n 𝕜)‖) ^ c) ν
  swap
  · rw [integral_undef h_int]
    positivity
  by_cases hempty : IsEmpty n ∧ c ≠ 0
  · have := hempty.1
    simp only [Subsingleton.elim (_ : Matrix n n 𝕜) 0, norm_zero, div_zero,
      zero_pow hempty.2, integral_zero]
    positivity
  have hν : ν {s | ‖(f s : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (h_int.measure_norm_ge_lt_top one_pos).ne (measure_mono ?_)
    intro s (hs : _ ≤ _)
    by_cases hc : c = 0
    · simp [hc]
    have : Nonempty n := not_isEmpty_iff.mp fun hn ↦ hempty ⟨hn, hc⟩
    have h₀ : 0 < ‖(f s : Matrix n n 𝕜)‖ := norm_pos_iff.mpr (f s).ne_zero
    have h₂ : ‖(f s : Matrix n n 𝕜)‖ ≤ 1 + 1 := by
      simpa only [norm_one] using norm_le_of_mem_closedBall (mem_closedBall_iff_norm.2 hs)
    rw [Set.mem_ofPred_eq, norm_pow, Real.norm_of_nonneg (div_nonneg zero_le_two h₀.le)]
    exact one_le_pow₀ ((one_le_div h₀).2 (by linarith))
  simp only [div_norm_pow_eq_mul_rpow_neg _ c] at h_int ⊢
  rw [integral_const_mul, mul_assoc]
  gcongr
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ by positivity)
    ((integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)) _).1
      h_int).aestronglyMeasurable, measureReal_def, ← ENNReal.toReal_ofReal hK,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν) hle

/-- Let `J` be a unitary matrix, `ν` a left-invariant measure on a group `S` and
`j : S →* unitaryGroupOf J` a homomorphism. For every natural `c > 2 d`, where `d` is the real
matrix dimension, the integral of `(2 / ‖j s‖) ^ c` is bounded by the mass of the pulled-back
operator-norm unit ball about `1` times `2 ^ c * (3 ^ d * c / (c - 2 d))`.
If the integrand is not integrable, its Bochner integral is `0`. -/
theorem integral_div_norm_pow_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s, (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      2 ^ c * (3 ^ finrank ℝ (Matrix n n 𝕜) * c / (c - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  have hc' : 2 * finrank ℝ (Matrix n n 𝕜) < (c : ℝ) := by exact_mod_cast hc
  refine integral_div_norm_pow_le_of_lintegral_le ν (fun s ↦ (j s : GL n 𝕜))
    (div_nonneg (by positivity) (sub_pos.mpr hc').le) ?_
  simpa only [one_mul] using lintegral_norm_mul_rpow_neg_le ν hJ j 1 hc'

/-- Let `J` be a unitary matrix, `ν` a right-invariant measure on a group `S` and
`j : S →* unitaryGroupOf J` a homomorphism. For every integer `c > 2 d`, where `d` is the real
dimension of the matrices,

`∫ (2 / ‖j s‖) ^ c ∂ν ≤ 2 ^ c 3 ^ d c / (c - 2 d) ν {s | ‖j s - 1‖ ≤ 1}`

in the operator norm. No finiteness assumption is needed: if the integrand is not integrable,
its integral is `0`. -/
theorem integral_div_norm_pow_le_of_isMulRightInvariant (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s, (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      2 ^ c * (3 ^ finrank ℝ (Matrix n n 𝕜) * c / (c - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  have hc' : 2 * finrank ℝ (Matrix n n 𝕜) < (c : ℝ) := by exact_mod_cast hc
  refine integral_div_norm_pow_le_of_lintegral_le ν (fun s ↦ (j s : GL n 𝕜))
    (div_nonneg (by positivity) (sub_pos.mpr hc').le) ?_
  simpa only [mul_one] using lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant ν hJ j 1 hc'

/-- For a unitary matrix `J` and a left-invariant measure `ν`, the scaled inverse power
`s ↦ (2 / ‖j s‖) ^ c` is integrable when the matrix operator norm of `j s` is a.e. measurable,
the pulled-back unit ball about `1` has finite measure, and `c > 2 d`, where `d` is the real
matrix dimension. -/
theorem integrable_div_norm_pow (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J}
    (hj : AEMeasurable (fun s ↦ ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ν)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    Integrable (fun s ↦ (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c) ν := by
  simp only [div_norm_pow_eq_mul_rpow_neg _ c]
  simpa only [one_mul] using (integrable_and_integral_norm_mul_rpow_neg_le ν hJ j 1
    (by simpa only [one_mul] using hj) hν (A := c) (by exact_mod_cast hc)).1.const_mul (2 ^ c)

variable [TopologicalSpace S]

omit [MeasurableSpace S] [MeasurableMul S] in
/-- For continuous `j`, the norm `s ↦ ‖y * j s‖` is continuous. -/
private theorem continuous_norm_val_mul {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (y : unitaryGroupOf J) :
    Continuous fun s ↦ ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ :=
  (Units.continuous_val.comp (continuous_subtypeVal.comp (continuous_const.mul hj))).norm

omit [MeasurableSpace S] [MeasurableMul S] in
/-- For continuous `j`, the norm `s ↦ ‖j s * y‖` is continuous. -/
private theorem continuous_norm_val_mul_right {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (y : unitaryGroupOf J) :
    Continuous fun s ↦ ‖(((j s * y : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ :=
  (Units.continuous_val.comp (continuous_subtypeVal.comp (hj.mul continuous_const))).norm

variable [OpensMeasurableSpace S]

/-- **Integrability of inverse powers of the norm on `unitaryGroupOf J`.** Let `J` be a unitary
matrix, `ν` a left-invariant measure on a topological group `S` and `j : S →* unitaryGroupOf J`
continuous, such that the ball `{s | ‖j s - 1‖ ≤ 1}` has finite measure. Then for every
`y ∈ unitaryGroupOf J` and every real `A > 2 d`, where `d` is the real dimension of the
matrices, `s ↦ ‖y * j s‖ ^ (-A)` is integrable, in the operator norm. -/
theorem integrable_norm_mul_rpow_neg (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    (y : unitaryGroupOf J) {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    Integrable (fun s ↦ ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ν := by
  exact (integrable_and_integral_norm_mul_rpow_neg_le ν hJ j y
    (continuous_norm_val_mul hj y).aemeasurable hν hA).1

/-- **Integrability of inverse norm powers under a right-invariant measure.** Let `S` be a group
with a topology whose open sets are measurable, `ν` a right-invariant measure on `S`, and
`j : S →* unitaryGroupOf J` continuous, with `J` unitary. If the ball `{s | ‖j s - 1‖ ≤ 1}`
has finite measure, then `s ↦ ‖j s * y‖ ^ (-A)` is integrable for every `A > 2 d`, where `d` is
the real matrix dimension. -/
theorem integrable_norm_mul_rpow_neg_of_isMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    (y : unitaryGroupOf J) {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    Integrable (fun s ↦ ‖(((j s * y : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ν := by
  refine ⟨((continuous_norm_val_mul_right hj y).aemeasurable.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun s ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact (lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant ν hJ j y hA).trans_lt
    (by finiteness)

/-- Let `J` be a unitary matrix, `ν` a right-invariant measure on a group `S` and
`j : S →* unitaryGroupOf J` continuous, such that the ball `{s | ‖j s - 1‖ ≤ 1}` has finite
measure. For every integer `c > 2 d`, where `d` is the real dimension of the matrices,
`s ↦ (2 / ‖j s‖) ^ c` is integrable, in the operator norm. -/
theorem integrable_div_norm_pow_of_isMulRightInvariant (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    Integrable (fun s ↦ (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c) ν := by
  simp only [div_norm_pow_eq_mul_rpow_neg _ c]
  simpa only [mul_one] using (integrable_norm_mul_rpow_neg_of_isMulRightInvariant ν hJ hj hν 1
    (A := c) (by exact_mod_cast hc)).const_mul (2 ^ c)

end Covering

variable [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]

/-- **Inverse powers of the norm are integrable for a Haar measure on `unitaryGroupOf J`.** For a
unitary matrix `J`, such as `diag(1, …, 1, -1, …, -1)` for `U(p, q)`, and a left-invariant measure
`μ` on `unitaryGroupOf J` that is finite on compact sets, `g ↦ ‖g‖ ^ (-A)` is integrable in the
operator norm for every real `A > 2 d`, where `d` is the real dimension of the matrices. -/
theorem integrable_norm_rpow_neg (μ : Measure (unitaryGroupOf J)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (hJ : J ∈ unitary (Matrix n n 𝕜)) {A : ℝ}
    (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    Integrable (fun g : unitaryGroupOf J ↦ ‖((g : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) μ := by
  have hcpt := isCompact_setOf_norm_sub_le (Unitary.isUnit_coe (U := ⟨J, hJ⟩)) 1 1
  simpa using integrable_norm_mul_rpow_neg μ hJ (j := .id _) continuous_id
    hcpt.measure_ne_top 1 hA

/-- **Integrability of functions of rapid polynomial decay on `unitaryGroupOf J`.** Let `J` be a
unitary matrix and `μ` a left-invariant measure on `unitaryGroupOf J` that is finite on compact
sets. An a.e. strongly measurable function `f` with `‖f g‖ * ‖g‖ ^ A ≤ K` for almost every `g`, in
the operator norm, is integrable for every real `A > 2 d`, where `d` is the real dimension of the
matrices. -/
theorem _root_.MeasureTheory.Measure.integrable_of_norm_mul_rpow_le {E : Type*}
    [NormedAddCommGroup E] (μ : Measure (unitaryGroupOf J)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (hJ : J ∈ unitary (Matrix n n 𝕜)) {f : unitaryGroupOf J → E}
    (hf : AEStronglyMeasurable f μ) {A K : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A)
    (hK : ∀ᵐ g ∂μ, ‖f g‖ * ‖((g : GL n 𝕜) : Matrix n n 𝕜)‖ ^ A ≤ K) : Integrable f μ := by
  cases isEmpty_or_nonempty n
  · have : Subsingleton (unitaryGroupOf J) := ⟨fun g h ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact .of_finite
  refine ((integrable_norm_rpow_neg μ hJ hA).const_mul K).mono' hf ?_
  filter_upwards [hK] with g hg
  have hnorm : 0 < ‖((g : GL n 𝕜) : Matrix n n 𝕜)‖ :=
    zero_lt_one.trans_le (one_le_norm_val_of_mem_unitaryGroupOf hJ g.property)
  rwa [Real.rpow_neg hnorm.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hnorm A)]

/-- **Lower bound for the measure of small balls.** For a left-invariant measure `μ` on
`unitaryGroupOf J` that is positive on open sets there is `v ≠ 0` such that, for `D ≥ 1`, the ball
`{u | ‖u - 1‖ ≤ D⁻¹}` has measure at least `v (9 D) ^ (-d)`, where `d` is the real dimension of
the matrices. This is the covering bound with `R = R' = 2` and `ε = D⁻¹`, applied to the
neighbourhood of `1` where `‖u‖ ≤ 2` and `‖u⁻¹‖ ≤ 2`. -/
theorem exists_le_mul_measure_setOf_norm_sub_one_le (μ : Measure (unitaryGroupOf J))
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] :
    ∃ v : ℝ≥0∞, v ≠ 0 ∧ ∀ D : ℝ, 1 ≤ D →
      v ≤ ENNReal.ofReal ((9 * D) ^ finrank ℝ (Matrix n n 𝕜)) *
        μ {u | ‖((u : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ D⁻¹} := by
  set j : unitaryGroupOf J →* GL n 𝕜 := (unitaryGroupOf J).subtype
  set T : Set (unitaryGroupOf J) := {u | ‖(((1 * j u : GL n 𝕜)) : Matrix n n 𝕜)‖ ≤ 2 ∧
    ‖(((1 * j u)⁻¹ : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ 2}
  refine ⟨μ T, ?_, fun D hD ↦ ?_⟩
  · -- `T` contains the open neighbourhood of `1` where both norms are less than `2`
    have h_cont : Continuous fun u : unitaryGroupOf J ↦ ((u : GL n 𝕜) : Matrix n n 𝕜) :=
      Units.continuous_val.comp continuous_subtypeVal
    have h_cont' :
        Continuous fun u : unitaryGroupOf J ↦ (((u : GL n 𝕜)⁻¹ : GL n 𝕜) : Matrix n n 𝕜) :=
      Units.continuous_val.comp (continuous_subtypeVal.comp continuous_inv)
    have h_open : IsOpen {u : unitaryGroupOf J | ‖((u : GL n 𝕜) : Matrix n n 𝕜)‖ < 2 ∧
        ‖(((u : GL n 𝕜)⁻¹ : GL n 𝕜) : Matrix n n 𝕜)‖ < 2} :=
      (isOpen_lt h_cont.norm continuous_const).inter (isOpen_lt h_cont'.norm continuous_const)
    have h_one : (1 : unitaryGroupOf J) ∈ {u : unitaryGroupOf J |
        ‖((u : GL n 𝕜) : Matrix n n 𝕜)‖ < 2 ∧
          ‖(((u : GL n 𝕜)⁻¹ : GL n 𝕜) : Matrix n n 𝕜)‖ < 2} := by
      simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, inv_one, Units.val_one]
      exact ⟨l2_opNorm_one_le.trans_lt one_lt_two, l2_opNorm_one_le.trans_lt one_lt_two⟩
    refine fun h ↦ h_open.measure_ne_zero μ ⟨1, h_one⟩ (measure_mono_null ?_ h)
    exact fun u hu ↦ by simpa [T, j] using And.imp le_of_lt le_of_lt hu
  · let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    have h := measure_setOf_norm_le_and_norm_inv_le_le μ j 1 (R := 2) (R' := 2)
      (inv_pos.2 (zero_lt_one.trans_le hD))
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) ?_ _)) _)
    rw [div_inv_eq_mul]
    linarith

end Matrix.unitaryGroupOf
