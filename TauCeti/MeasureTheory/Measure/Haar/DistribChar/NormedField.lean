/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct

/-!
# Haar measure and the norm on finite products of normed fields

Let `K` be a locally compact normed field whose norm is its modulus, the factor by which
multiplication scales Haar measure, as for the normalised absolute value of a nonarchimedean local
field. Then `√(‖x‖⁻¹ - 1)`, which is of order `‖x‖^(-1/2)` near `0`, is integrable. If `K` is not
discrete, a ball of radius `ρ` has measure at most a constant times `ρ`.

For a finite product `A` of such fields, the modulus of a unit is the product of the norms of its
components, and the inverse modulus of a unit `u` is at most `g(u)²` for a locally integrable
function `g` on `A`. If the factors are not discrete, almost every element of `A` is a unit. The
last two are the conditions on units in the definition of a place (`TauCeti.HermitianPlace`).

## Main results

* `TauCeti.measure_closedBall_le_of_distribHaarChar_eq`: if `1 < ‖a‖` for some `a`, a ball of
  radius `ρ` has measure at most `ρ ‖a‖` times that of the unit ball.
* `TauCeti.integrable_sqrt_inv_norm_sub_one`: `√(‖x‖⁻¹ - 1)` is integrable.
* `TauCeti.distribHaarChar_pi_eq_prod_nnnorm`: the modulus of a unit of a finite product of fields.
* `TauCeti.ae_isUnit_pi`: almost every element of a finite product of non-discrete locally compact
  fields is a unit.
* `TauCeti.exists_locallyIntegrable_inv_distribHaarChar_le_pi`: the bound for the inverse modulus.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory* (1967), §2.2.

The bound for the balls and the integrability follow
`New.volume_setOf_le_sqrt_inv_norm_sub_one_le` and
`New.locallyIntegrable_one_add_sqrt_inv_norm_sub_one` in
`src/Lib/Adelic/Adeles/SemilocalProducts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where `K` is a completion of a number field.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace TauCeti

section Field

variable {K : Type*} [NormedField K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Let `K` be a locally compact normed field whose norm is its modulus, with unit ball `D` and an
element `a` with `1 < ‖a‖`. A ball of radius `ρ` has Haar measure at most `ρ ‖a‖ μ(D)`. -/
theorem measure_closedBall_le_of_distribHaarChar_eq (μ : Measure K) [μ.IsAddHaarMeasure]
    [μ.Regular] (h : ∀ u : Kˣ, distribHaarChar K u = ‖(u : K)‖₊) {a : K} (ha : 1 < ‖a‖) {ρ : ℝ}
    (hρ : 0 < ρ) : μ (closedBall 0 ρ) ≤ .ofReal (ρ * ‖a‖) * μ (closedBall 0 1) := by
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ioc_zpow hρ ha
  have ha₀ : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans ha)
  let u : Kˣ := Units.mk0 a ha₀ ^ (n + 1)
  have hu : ‖(u : K)‖ = ‖a‖ ^ (n + 1) := by simp [u]
  have hu₀ : 0 < ‖(u : K)‖ := norm_pos_iff.2 u.ne_zero
  calc μ (closedBall 0 ρ) ≤ μ (u • closedBall (0 : K) 1) := by
        refine measure_mono fun x hx ↦ mem_smul_set_iff_inv_smul_mem.2 ?_
        rw [mem_closedBall_zero_iff] at hx ⊢
        rw [Units.smul_def, smul_eq_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
          inv_mul_le_one₀ hu₀, hu]
        exact hx.trans hn'
    _ = ‖(u : K)‖₊ * μ (closedBall 0 1) := by rw [← distribHaarChar_mul, h]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hu, zpow_add₀ (norm_ne_zero_iff.2 ha₀),
          zpow_one]
        gcongr

/-- On a locally compact normed field `K` whose norm is its modulus, `√(‖x‖⁻¹ - 1)` is integrable
for Haar measure. The root vanishes for `1 ≤ ‖x‖`, and near `0` it is of order `‖x‖^(-1/2)`. -/
theorem integrable_sqrt_inv_norm_sub_one (μ : Measure K) [μ.IsAddHaarMeasure] [μ.Regular]
    (h : ∀ u : Kˣ, distribHaarChar K u = ‖(u : K)‖₊) : Integrable (fun x : K ↦ √(‖x‖⁻¹ - 1)) μ := by
  by_cases hK : ∃ a : K, 1 < ‖a‖
  swap
  · -- the norm is trivial, and the root vanishes everywhere
    push Not at hK
    have h₀ (x : K) : √(‖x‖⁻¹ - 1) = 0 := by
      rcases eq_or_ne x 0 with rfl | -
      · simp [Real.sqrt_eq_zero_of_nonpos]
      · have := hK x⁻¹
        rw [norm_inv] at this
        exact Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 this)
    simp [h₀]
  obtain ⟨a, ha⟩ := hK
  let _ : NontriviallyNormedField K := { ‹NormedField K› with non_trivial := ⟨a, ha⟩ }
  have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hD : μ (closedBall 0 1) < ∞ := (isCompact_closedBall 0 1).measure_lt_top
  -- layer cake: the points where the root is at least `t` lie in the ball of radius `(1 + t²)⁻¹`
  have h_level (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      μ {x : K | t ≤ √(‖x‖⁻¹ - 1)} ≤
        .ofReal ((1 + t ^ 2)⁻¹ * ‖a‖) * μ (closedBall 0 1) := by
    refine (measure_mono fun x hx ↦ ?_).trans
      (measure_closedBall_le_of_distribHaarChar_eq μ h ha (by positivity))
    have hx' : t ^ 2 ≤ ‖x‖⁻¹ - 1 := (Real.le_sqrt' ht).1 hx
    rw [mem_closedBall_zero_iff]
    exact le_inv_of_le_inv₀ (by positivity) (by linarith)
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ Real.sqrt_nonneg _)).2 ?_⟩
  calc ∫⁻ x, .ofReal √(‖x‖⁻¹ - 1) ∂μ
      = ∫⁻ t in Ioi (0 : ℝ), μ {x : K | t ≤ √(‖x‖⁻¹ - 1)} :=
        lintegral_eq_lintegral_meas_le _ (.of_forall fun x ↦ Real.sqrt_nonneg _) (by fun_prop)
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), .ofReal ((1 + t ^ 2)⁻¹ * ‖a‖) * μ (closedBall 0 1) :=
        setLIntegral_mono' measurableSet_Ioi h_level
    _ = (∫⁻ t in Ioi (0 : ℝ), .ofReal ((1 + t ^ 2)⁻¹ * ‖a‖)) * μ (closedBall 0 1) :=
        lintegral_mul_const' _ _ hD.ne
    _ < ∞ := ENNReal.mul_lt_top
        (integrable_inv_one_add_sq.mul_const ‖a‖).restrict.lintegral_lt_top hD

end Field

section Pi

variable {ι : Type*} {K : ι → Type*} [∀ i, NormedField (K i)]
  [∀ i, LocallyCompactSpace (K i)] [∀ i, SecondCountableTopology (K i)]

/-- On a finite product of locally compact normed fields whose norms are their moduli, the modulus
of a unit is the product of the norms of its components. -/
theorem distribHaarChar_pi_eq_prod_nnnorm [Fintype ι]
    (h : ∀ i, ∀ u : (K i)ˣ, distribHaarChar (K i) u = ‖(u : K i)‖₊)
    (u : (∀ i, K i)ˣ) : distribHaarChar (∀ i, K i) u = ∏ i, ‖(u : ∀ i, K i) i‖₊ := by
  -- the group `∏ i, (K i)ˣ` acts on `K i` through its `i`-th component
  let (i : ι) : DistribMulAction (∀ i, (K i)ˣ) (K i) :=
    DistribMulAction.compHom _ (Pi.evalMonoidHom _ i)
  let (i : ι) : ContinuousConstSMul (∀ i, (K i)ˣ) (K i) := ⟨fun v ↦ continuous_const_smul (v i)⟩
  let v : ∀ i, (K i)ˣ := MulEquiv.piUnits u
  calc distribHaarChar (∀ i, K i) u
      = ∏ i, distribHaarChar (K i) v := by
        -- multiplication by `u` is the action of its components on the coordinates
        rw [← distribHaarChar_pi]
        refine (ContinuousAddEquiv.refl _).distribHaarChar_eq u v fun x ↦ funext fun i ↦ ?_
        simp [v, MulAction.compHom_smul_def, Units.smul_def]
    _ = ∏ i, ‖(u : ∀ i, K i) i‖₊ := Finset.prod_congr rfl fun i _ ↦
        (distribHaarChar_compHom (Pi.evalMonoidHom (fun i ↦ (K i)ˣ) i) v).trans (by simp [h, v])

variable [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]

/-- In a finite product of non-discrete locally compact fields, almost every element is a unit for
Haar measure. -/
theorem ae_isUnit_pi [Finite ι] [∀ i, (𝓝[≠] (0 : K i)).NeBot] (μ : Measure (∀ i, K i))
    [μ.IsAddHaarMeasure] : ∀ᵐ x ∂μ, IsUnit x := by
  have := Fintype.ofFinite ι
  let ν : Measure (∀ i, K i) := .pi fun _ ↦ .addHaar
  rw [Measure.isAddLeftInvariant_eq_smul μ ν]
  refine Measure.ae_smul_measure ?_ _
  simp only [Pi.isUnit_iff, isUnit_iff_ne_zero]
  exact ae_all_iff.2 fun i ↦ Measure.ae_eval_ne _ i 0

/-- Let `A` be a finite product of locally compact normed fields whose norms are their moduli.
Then the inverse modulus `(mod u)⁻¹` of a unit `u` is at most `g(u)²` for a locally integrable
function `g` on `A`, namely `g(x) = ∏ i, (1 + √(‖x i‖⁻¹ - 1))`. -/
theorem exists_locallyIntegrable_inv_distribHaarChar_le_pi [Finite ι]
    (h : ∀ i, ∀ u : (K i)ˣ, distribHaarChar (K i) u = ‖(u : K i)‖₊)
    (μ : Measure (∀ i, K i)) [μ.IsAddHaarMeasure] :
    ∃ g : (∀ i, K i) → ℝ, LocallyIntegrable g μ ∧
      ∀ u : (∀ i, K i)ˣ, (distribHaarChar (∀ i, K i) u)⁻¹ ≤ ‖g u‖₊ ^ 2 := by
  have := Fintype.ofFinite ι
  let ν : Measure (∀ i, K i) := .pi fun _ ↦ .addHaar
  refine ⟨fun x ↦ ∏ i, (1 + √(‖x i‖⁻¹ - 1)), fun x ↦ ?_, fun u ↦ ?_⟩
  · -- near `x` the function is a product of functions integrable near the components of `x`
    have h_loc (i : ι) : LocallyIntegrable (fun y : K i ↦ 1 + √(‖y‖⁻¹ - 1)) Measure.addHaar :=
      (locallyIntegrable_const 1).add
        (integrable_sqrt_inv_norm_sub_one _ (h i)).locallyIntegrable
    choose C hC hC_int using fun i ↦ h_loc i (x i)
    refine ⟨univ.pi C, set_pi_mem_nhds finite_univ fun i _ ↦ hC i, ?_⟩
    rw [Measure.isAddLeftInvariant_eq_smul μ ν, IntegrableOn, Measure.restrict_smul,
      Measure.restrict_pi_pi]
    exact (Integrable.fintype_prod_dep hC_int).smul_measure_nnreal
  · have h_real (r : ℝ) : r ≤ (1 + √(r - 1)) ^ 2 := by
      rcases le_total 1 r with hr | hr
      · nlinarith [Real.sq_sqrt (sub_nonneg.2 hr), Real.sqrt_nonneg (r - 1)]
      · nlinarith [Real.sqrt_nonneg (r - 1)]
    rw [distribHaarChar_pi_eq_prod_nnnorm h, ← NNReal.coe_le_coe]
    push_cast
    rw [← Finset.prod_inv_distrib, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
    gcongr with i
    exact h_real _

end Pi

end TauCeti
