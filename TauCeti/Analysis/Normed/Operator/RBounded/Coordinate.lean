/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Coordinate functionals on finite supremum spaces

On the finite supremum space `ι → 𝕜`, the coordinate functionals weighted by scalars `cᵢ` form
the family `{cᵢ • proj i | i ∈ ι}`. Its second-moment family bound for uniform signs or phases is
exactly the Euclidean norm `‖c‖₂` of the weights. Without weights the `n` coordinate functionals
on `ℓ∞ⁿ` thus have R-bound `√n`. These scalar-valued families are the test cases for comparing
R-bounds with Gaussian bounds on inputs without finite cotype.

The upper estimate holds for every centered law with finite second moment, including standard
Gaussian laws, and for tests with repeated operators. At a coordinate `i`, the projection of the
input random sum has Euclidean norm at most the input moment. Each output summand is the weight of
its coordinate times the input entry at that coordinate. Summing the squared weights against these
Euclidean norms bounds the output. Testing on the basis vectors gives a lower bound for every
centered law with second absolute moment one: `‖c‖₂` divided by the random norm of the basis
vectors. For a unit law this attains the upper bound, since the random sum of the basis vectors has
supremum norm one almost surely.

The main statements are:

* `TauCeti.RBounded.familyBound_range_smul_proj_le`: the bound by `‖c‖₂` for centered laws with
  finite second moment.
* `TauCeti.RBounded.div_lawNorm_pi_single_le_familyBound_range_smul_proj`: the lower bound from
  testing on the basis vectors.
* `TauCeti.RBounded.familyBound_range_smul_proj`: equality for unit laws.
* `TauCeti.RBounded.familyBound_range_proj`: the unweighted coordinate functionals have bound
  `√(card ι)` for unit laws.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6.b, pp. 237–240.
* S. Kwapień, M. Veraar and L. Weis, *R-boundedness versus γ-boundedness*, Ark. Mat. 54 (2016),
  125–145.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- The Euclidean estimate behind `familyBound_range_smul_proj_le`: if every coordinate column
`(xⱼ i)ⱼ` of an array has Euclidean norm at most `a`, then the entries `xⱼ (σ j)` selected by
`σ`, weighted by `c (σ j)`, have Euclidean norm at most `‖c‖₂ * a`. -/
private theorem norm_toLp_mul_apply_le {k : ℕ} (c : ι → 𝕜) (σ : Fin k → ι) (x : Fin k → ι → 𝕜)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ i, ‖WithLp.toLp 2 (fun j ↦ x j i)‖ ≤ a) :
    ‖WithLp.toLp 2 (fun j ↦ c (σ j) * x j (σ j))‖ ≤ ‖WithLp.toLp 2 c‖ * a := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  simp only [mul_pow, PiLp.norm_sq_eq_of_L2, norm_mul]
  calc ∑ j, ‖c (σ j)‖ ^ 2 * ‖x j (σ j)‖ ^ 2
      ≤ ∑ j, ∑ i, ‖c i‖ ^ 2 * ‖x j i‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum (f := fun i ↦ ‖c i‖ ^ 2 * ‖x j i‖ ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ (σ j))
    _ = ∑ i, ‖c i‖ ^ 2 * ∑ j, ‖x j i‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ i, ‖c i‖ ^ 2 * a ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [PiLp.norm_sq_eq_of_L2] using pow_le_pow_left₀ (norm_nonneg _) (ha i) 2
    _ = (∑ i, ‖c i‖ ^ 2) * a ^ 2 := by rw [Finset.sum_mul]

/-- **Coordinate functionals, upper bound.** For a centered coefficient law with finite second
moment, the coordinate functionals on the finite supremum space `ι → 𝕜`, weighted by `c`, have
second-moment family bound at most the Euclidean norm `‖c‖₂` of the weights. The tests may repeat
coordinates. -/
theorem familyBound_range_smul_proj_le (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (c : ι → 𝕜) :
    familyBound ν 2 2
        (range fun i ↦ c i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i) ≤
      ENNReal.ofReal ‖WithLp.toLp 2 c‖ := by
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose σ hσ using hT
  obtain rfl : T = fun j ↦ c (σ j) • ContinuousLinearMap.proj (σ j) := funext fun j ↦ (hσ j).symm
  set m := eLpNorm id 2 ν
  set A := lawNorm ν 2 x
  -- The `i`-th coordinate of the input random sum has Euclidean norm at most the input moment.
  have hcol (i : ι) : m * ENNReal.ofReal ‖WithLp.toLp 2 (fun j ↦ x j i)‖ ≤ A := by
    rw [← lawNorm_two_eq hν h0]
    simpa using (LinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i).lawNorm_comp_le (ν := ν)
      (s := 2) (C := 1) (fun v ↦ by simpa using norm_le_pi_norm v i) x
  have hout : lawNorm ν 2 (fun j ↦ (c (σ j) • ContinuousLinearMap.proj (R := 𝕜)
      (φ := fun _ : ι ↦ 𝕜) (σ j)) (x j)) =
        m * ENNReal.ofReal ‖WithLp.toLp 2 (fun j ↦ c (σ j) * x j (σ j))‖ := by
    rw [← lawNorm_two_eq hν h0]
    simp
  rw [hout]
  rcases eq_or_ne m 0 with hm | hm
  · simp [hm]
  have hmtop : m ≠ ∞ := hν.eLpNorm_ne_top
  have hAm : A / m ≠ ∞ := ENNReal.div_ne_top (hν.lawNorm_ne_top x) hm
  have hcol' (i : ι) : ‖WithLp.toLp 2 (fun j ↦ x j i)‖ ≤ (A / m).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hAm, ENNReal.le_div_iff_mul_le (.inl hm) (.inl hmtop),
      mul_comm]
    exact hcol i
  calc m * ENNReal.ofReal ‖WithLp.toLp 2 (fun j ↦ c (σ j) * x j (σ j))‖
      ≤ m * ENNReal.ofReal (‖WithLp.toLp 2 c‖ * (A / m).toReal) := by
        gcongr
        exact norm_toLp_mul_apply_le c σ x ENNReal.toReal_nonneg hcol'
    _ = ENNReal.ofReal ‖WithLp.toLp 2 c‖ * A := by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal hAm, mul_left_comm,
          ENNReal.mul_div_cancel hm hmtop]

/-- **Coordinate functionals, basis-vector test.** For a centered coefficient law with second
absolute moment one, the basis vectors of `ι → 𝕜` test the coordinate functionals weighted by `c`
with output moment `‖c‖₂`. The second-moment family bound is therefore at least `‖c‖₂` divided by
the random norm of the basis vectors. -/
theorem div_lawNorm_pi_single_le_familyBound_range_smul_proj [DecidableEq ι]
    (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (c : ι → 𝕜) :
    ENNReal.ofReal ‖WithLp.toLp 2 c‖ / lawNorm ν 2 (fun i ↦ (Pi.single i 1 : ι → 𝕜)) ≤
      familyBound ν 2 2
        (range fun i ↦ c i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i) := by
  -- On the basis vectors the weighted coordinate functionals return the weights.
  have hout : lawNorm ν 2 (fun i ↦ (c i • ContinuousLinearMap.proj (R := 𝕜)
      (φ := fun _ : ι ↦ 𝕜) i) (Pi.single i 1)) = ENNReal.ofReal ‖WithLp.toLp 2 c‖ := by
    simp [lawNorm_two_eq_ofReal_sqrt h0 h2, PiLp.norm_eq_of_L2]
  rw [← hout]
  exact div_le_familyBound_of_fintype (fun i ↦ mem_range_self i) _

/-- **Coordinate functionals.** For a unit coefficient law, such as uniform signs over `ℝ` or
uniform phases over `ℂ`, the coordinate functionals on the finite supremum space `ι → 𝕜`,
weighted by `c`, have second-moment family bound exactly the Euclidean norm `‖c‖₂` of the
weights. The basis vectors attain the bound. -/
theorem familyBound_range_smul_proj (hu : IsUnitLaw ν) (c : ι → 𝕜) :
    familyBound ν 2 2
        (range fun i ↦ c i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i) =
      ENNReal.ofReal ‖WithLp.toLp 2 c‖ := by
  classical
  refine le_antisymm (familyBound_range_smul_proj_le (hu.memLp_id 2) hu.integral_id c) ?_
  -- The random sum of the basis vectors has supremum norm one almost surely.
  have hin : lawNorm ν 2 (fun i ↦ (Pi.single i 1 : ι → 𝕜)) ≤ 1 := by
    have hz : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν), ∀ i, ‖z i‖ = 1 :=
      ae_all_iff.2 fun i ↦
        (measurePreserving_eval (fun _ ↦ ν) i).quasiMeasurePreserving.ae hu.ae_norm_eq_one
    rw [lawNorm_def]
    refine (eLpNorm_le_of_ae_bound (C := 1)
      ((hu.memLp_id 2).sum_smul_pi _).aestronglyMeasurable ?_).trans (by simp)
    filter_upwards [hz] with z hz
    rw [← pi_eq_sum_univ' z]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (hz i).le
  calc ENNReal.ofReal ‖WithLp.toLp 2 c‖
      = ENNReal.ofReal ‖WithLp.toLp 2 c‖ / 1 := (div_one _).symm
    _ ≤ ENNReal.ofReal ‖WithLp.toLp 2 c‖ /
          lawNorm ν 2 (fun i ↦ (Pi.single i 1 : ι → 𝕜)) := ENNReal.div_le_div_left hin _
    _ ≤ _ := div_lawNorm_pi_single_le_familyBound_range_smul_proj
        hu.integral_id hu.integral_norm_sq c

/-- **Unweighted coordinate functionals.** For a unit coefficient law, the coordinate functionals
on the finite supremum space `ι → 𝕜` have second-moment family bound exactly `√(card ι)`. -/
theorem familyBound_range_proj (hu : IsUnitLaw ν) :
    familyBound ν 2 2 (range (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜))) =
      ENNReal.ofReal √(Fintype.card ι) := by
  have h := familyBound_range_smul_proj hu (1 : ι → 𝕜)
  simp only [Pi.one_apply, one_smul] at h
  rw [h, PiLp.norm_eq_of_L2]
  simp

end TauCeti.RBounded
