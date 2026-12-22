/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Fourier.PeriodicSinc
public import TauCeti.Analysis.Fourier.Torus.Projection
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Data.ENNReal.Weights
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Fourier transforms of functions constant on lattice cubes

Fix `a > 0` and a finitely supported family `c : ℤᵈ →₀ X` of vectors. The function on `ℝᵈ` equal
to `c k` on the cube `a ([0, 1]ᵈ - k)` (up to the cube boundaries) has Fourier transform

`𝓕 f (ξ) = aᵈ ∏ⱼ exp (-π i a ξⱼ) sinc (π a ξⱼ) • P (a ξ)`,

where `P (t) = ∑ₖ exp (2π i ⟨k, t⟩) c k` is the trigonometric polynomial on the torus `𝕋ᵈ` with
coefficients `c` (`TauCeti.fourier_sum_indicator_cube`). Integrating the `q`-th power of its norm
and folding `ℝᵈ` onto the unit cube by periodicity of `P` gives, for every `q > 1`,

`∫ ‖𝓕 f‖^q = a^((q - 1) d) ∫_{(0, 1]ᵈ} ∏ⱼ H_q(tⱼ) ‖P (t)‖^q dt`,

with the periodized sinc powers `H_q(t) = ∑_{m ∈ ℤ} |sinc (π (t + m))|^q` of
`TauCeti.sincPeriodicSum` (`TauCeti.lintegral_rpow_eNorm_fourier_sum_indicator_cube`).

With the normalization `a^(-d/p)` of the values, where `1/p + 1/q = 1`, the factor `a^((q - 1) d)`
disappears. The bounds `C_q ≤ H_q ≤ 1` for `q ≥ 2`, where `C_q` is the infimum
`TauCeti.sincLower`, then compare the `L^q` norm of the Fourier transform on `ℝᵈ` with the `L^q`
norm of `P` on the torus:

`C_q^(d/q) ‖P‖_{L^q(𝕋ᵈ)} ≤ ‖𝓕 f‖_{L^q(ℝᵈ)} ≤ ‖P‖_{L^q(𝕋ᵈ)}`

(`TauCeti.sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube` and
`TauCeti.eLpNorm_fourier_sum_indicator_cube_le`). The upper bound also holds at the endpoint
`q = ∞`, `p = 1`, where it follows pointwise from `|sinc| ≤ 1`. These inequalities pass bounds
for the Fourier transform between `ℝᵈ` and the lattice `ℤᵈ`, the step in comparing Fourier type on
Euclidean space with Fourier type on the torus.

At the scale `a = 1` the lattice translates of the unit cube tile `ℝᵈ`, so the function equal to
`c k` on the cube `[0, 1]ᵈ - k` has `Lᵖ` norm `‖c‖_{ℓᵖ(ℤᵈ)}` for `0 < p < ∞`.

## Main results

* `TauCeti.eLpNorm_finsupp_sum_indicator_Ioc`: the function equal to `c k` on the half-open cube
  `(0, 1]ᵈ - k` has the `Lᵖ` norm of `c` in `ℓᵖ(ℤᵈ)`, for `0 < p < ∞`.
* `TauCeti.finsupp_sum_indicator_Icc_ae_eq`, `TauCeti.memLp_finsupp_sum_indicator_Icc`: the
  function equal to `c k` on the closed cube `[0, 1]ᵈ - k` agrees almost everywhere with it, and
  lies in every `Lʳ`.
* `TauCeti.fourier_indicator_cube`: the Fourier transform of a vector times the indicator of the
  cube `a ([0, 1]ᵈ - k)`.
* `TauCeti.fourier_sum_indicator_cube`, `TauCeti.norm_fourier_sum_indicator_cube`: the Fourier
  transform of a function constant on the cubes `a ([0, 1]ᵈ - k)`, and its norm.
* `TauCeti.lintegral_rpow_eNorm_fourier_sum_indicator_cube`: the integral of the `q`-th power of
  its norm, for `q > 1`, as an integral over the unit cube weighted by the periodized sinc powers.
* `TauCeti.sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube`,
  `TauCeti.eLpNorm_fourier_sum_indicator_cube_le`: the two-sided comparison with the trigonometric
  polynomial on the torus.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Chapter 2, on Fourier type and the passage between `ℝᵈ` and the torus.
-/

public section

noncomputable section

open Complex MeasureTheory Set UnitAddTorus
open TauCeti.UnitAddTorus (proj proj_apply)
open scoped ENNReal Real RealInnerProductSpace FourierTransform

namespace TauCeti

/-! ### Functions constant on the unit lattice cubes -/

section UnitCubes

variable {d X : Type*} [NormedAddCommGroup X]

/-- A point of the half-open unit cube `(0, 1]ᵈ`, translated by the lattice point `n`, lies in
the half-open cube `(0, 1]ᵈ - k` exactly when `k = -n`. -/
private theorem forall_add_latticePoint_add_mem_Ioc_iff {v : EuclideanSpace ℝ d}
    (hv : ∀ j, v j ∈ Ioc (0 : ℝ) 1) (n k : d → ℤ) :
    (∀ j, (v + latticePoint n) j + k j ∈ Ioc (0 : ℝ) 1) ↔ k = -n := by
  simp only [funext_iff, Pi.neg_apply]
  refine forall_congr' fun j ↦ ?_
  obtain ⟨h₁, h₂⟩ := hv j
  simp only [PiLp.add_apply, latticePoint_apply, mem_Ioc]
  constructor
  · rintro ⟨h₃, h₄⟩
    have h₅ : (-1 : ℝ) < ((n j + k j : ℤ) : ℝ) := by push_cast; linarith
    have h₆ : ((n j + k j : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h₇ : -1 < n j + k j := by exact_mod_cast h₅
    have h₈ : n j + k j < 1 := by exact_mod_cast h₆
    omega
  · intro h
    have h' : ((n j : ℤ) : ℝ) + k j = 0 := by exact_mod_cast (by omega : n j + k j = 0)
    constructor <;> linarith

/-- The half-open lattice cube `(0, 1]ᵈ - k` is measurable. -/
theorem measurableSet_setOf_forall_add_mem_Ioc [Countable d] (k : d → ℤ) :
    MeasurableSet {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1} :=
  PiLp.measurableSet_setOf_forall_mem (s := fun j ↦ (· + (k j : ℝ)) ⁻¹' Ioc 0 1) fun _ ↦
    measurable_add_const _ measurableSet_Ioc

/-- The function equal to `c k` on the half-open cube `(0, 1]ᵈ - k` takes the value `c (-n)` on
`(0, 1]ᵈ + n`. -/
private theorem finsupp_sum_indicator_Ioc_add_latticePoint (c : (d → ℤ) →₀ X)
    {v : EuclideanSpace ℝ d} (hv : ∀ j, v j ∈ Ioc (0 : ℝ) 1) (n : d → ℤ) :
    (c.sum fun k y ↦ {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1}.indicator
      (fun _ ↦ y) (v + latticePoint n)) = c (-n) := by
  rw [Finsupp.sum_eq_single (-n)]
  · exact indicator_of_mem ((forall_add_latticePoint_add_mem_Ioc_iff hv n (-n)).2 rfl) _
  · exact fun k _ hk ↦ indicator_of_notMem
      (fun h ↦ hk ((forall_add_latticePoint_add_mem_Ioc_iff hv n k).1 h)) _
  · simp

variable [Fintype d]

/-- The closed lattice cube `[0, 1]ᵈ - k` agrees almost everywhere with the half-open cube
`(0, 1]ᵈ - k`. -/
theorem setOf_forall_add_mem_Icc_ae_eq (k : d → ℤ) :
    {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Icc (0 : ℝ) 1} =ᵐ[volume]
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1} := by
  convert (measurePreserving_add_right volume (latticePoint k)).quasiMeasurePreserving
    |>.preimage_ae_eq TauCeti.UnitAddTorus.setOf_forall_mem_Ioc_ae_eq_Icc.symm using 1 <;>
    ext u <;> simp only [mem_ofPred_eq, mem_preimage, PiLp.add_apply, latticePoint_apply]

/-- The half-open lattice cube `(0, 1]ᵈ - k` has volume one. -/
theorem volume_setOf_forall_add_mem_Ioc (k : d → ℤ) :
    volume {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1} = 1 := by
  simpa only [preimage_ofPred_eq, PiLp.add_apply, latticePoint_apply] using
    (measure_preimage_add_right volume (latticePoint k) _).trans
      TauCeti.UnitAddTorus.volume_setOf_forall_mem_Ioc

/-- The function equal to `c k` on the half-open cube `(0, 1]ᵈ - k` has the `Lᵖ` norm of `c` in
`ℓᵖ(ℤᵈ)`, for `0 < p < ∞`. -/
theorem eLpNorm_finsupp_sum_indicator_Ioc {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (c : (d → ℤ) →₀ X) :
    eLpNorm (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) p volume =
      eLpNorm c p Measure.count := by
  have hmeas : StronglyMeasurable fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1}.indicator (fun _ ↦ y) u := by
    simp only [Finsupp.sum]
    exact Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      stronglyMeasurable_const.indicator (measurableSet_setOf_forall_add_mem_Ioc k)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas.aestronglyMeasurable,
    eLpNorm_count_eq_tsum hp0 hp]
  congr 1
  -- Unfold the integral over `ℝᵈ` to the unit cube, on which the lattice translates take the
  -- values `c (-n)`.
  rw [TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_tsum_add_latticePoint
    (hmeas.eNorm.pow_const _).aemeasurable]
  rw [setLIntegral_congr_fun (PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Ioc)
    (g := fun _ ↦ ∑' n : d → ℤ, ‖c (-n)‖ₑ ^ p.toReal)
    fun v hv ↦ by simp only [finsupp_sum_indicator_Ioc_add_latticePoint c hv]]
  rw [setLIntegral_const, TauCeti.UnitAddTorus.volume_setOf_forall_mem_Ioc, mul_one]
  exact (Equiv.neg (d → ℤ)).tsum_eq fun n ↦ ‖c n‖ₑ ^ p.toReal

/-- The function equal to `c k` on the closed cube `[0, 1]ᵈ - k` agrees almost everywhere with the
function equal to `c k` on the half-open cube `(0, 1]ᵈ - k`. -/
theorem finsupp_sum_indicator_Icc_ae_eq (c : (d → ℤ) →₀ X) :
    (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) =ᵐ[volume]
      fun u ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1}.indicator (fun _ ↦ y) u := by
  have h := (Filter.eventually_all_finset c.support).2 fun k _ ↦
    indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ c k) (setOf_forall_add_mem_Icc_ae_eq k)
  filter_upwards [h] with u hu
  exact Finset.sum_congr rfl hu

/-- The function equal to `c k` on the closed cube `[0, 1]ᵈ - k` lies in every `Lʳ`. -/
theorem memLp_finsupp_sum_indicator_Icc (r : ℝ≥0∞) (c : (d → ℤ) →₀ X) :
    MemLp (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u)
      r volume := by
  refine MemLp.ae_eq (finsupp_sum_indicator_Icc_ae_eq c).symm ?_
  simp only [Finsupp.sum]
  exact memLp_finsetSum _ fun k _ ↦ memLp_indicator_const r
    (measurableSet_setOf_forall_add_mem_Ioc k).nullMeasurableSet (c k)
    (.inr (by rw [volume_setOf_forall_add_mem_Ioc]; exact ENNReal.one_ne_top))

end UnitCubes

/-! ### Cubes -/

/-- The integrand of the Fourier transform of `y` times the indicator of the cube
`a ([0, 1]ᵈ - k)` is a product of one-dimensional factors. -/
private theorem fourierChar_smul_indicator_cube_eq {d X : Type*} [Fintype d]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (a : ℝ) (k : d → ℤ) (y : X)
    (ξ v : EuclideanSpace ℝ d) :
    𝐞 (-⟪v, ξ⟫) • {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
      (fun _ ↦ y) v =
      (∏ j, {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}.indicator
        (fun x ↦ cexp (↑(-2 * π * x * ξ j) * I)) (v j)) • y := by
  classical
  by_cases hv : v ∈ {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}
  · rw [indicator_of_mem hv, Finset.prod_congr rfl fun j _ ↦
      indicator_of_mem (s := {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}) (hv j) _,
      Circle.smul_def, Real.fourierChar_apply, ← Complex.exp_sum]
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · obtain ⟨j, hj⟩ := not_forall.1 hv
    rw [indicator_of_notMem hv, Finset.prod_eq_zero (Finset.mem_univ j)
      (indicator_of_notMem (s := {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}) hj _), smul_zero,
      zero_smul]

/-- The one-dimensional factors of the cube `a ([0, 1]ᵈ - k)` are indicators of intervals of
length `a`. -/
private theorem setOf_div_add_mem_Icc_eq {a : ℝ} (ha : 0 < a) (k : ℤ) :
    {x : ℝ | x / a + k ∈ Icc (0 : ℝ) 1} = Icc (a * -k) (a * -k + a) := by
  ext x
  have hx : x = a * (x / a) := by field_simp
  simp only [mem_ofPred_eq, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

variable {d X : Type*} [Fintype d] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The one-dimensional factor of the cube `a ([0, 1]ᵈ - k)` in the direction `j`, against the
Fourier kernel at frequency `w`. -/
private theorem integral_indicator_div_add_mem_Icc {a : ℝ} (ha : 0 < a) (k : ℤ) (w : ℝ) :
    ∫ x, {x : ℝ | x / a + k ∈ Icc (0 : ℝ) 1}.indicator (fun x ↦ cexp (↑(-2 * π * x * w) * I)) x =
      a * cexp (-(2 * π * (a * -k) * w : ℝ) * I) *
        (cexp (-(π * a * w : ℝ) * I) * Real.sinc (π * a * w)) := by
  have hexp : cexp (-(2 * π * (a * -k) * w : ℝ) * I) * cexp (-(π * a * w : ℝ) * I) =
      cexp (-(π * (a * -k + (a * -k + a)) * w : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ha' : (a : ℂ) = ((a * -k + a : ℝ) : ℂ) - ((a * -k : ℝ) : ℂ) := by
    push_cast
    ring
  rw [mul_assoc, ← mul_assoc (cexp _), hexp, ha',
    show π * a * w = π * (a * -k + a - a * -k) * w by ring,
    ← fourier_indicator_Icc_one (by linarith), Real.fourier_real_eq_integral_exp_smul,
    setOf_div_add_mem_Icc_eq ha]
  congr 1
  ext x
  simp only [indicator_apply, Pi.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The product of the one-dimensional factors of the cube `a ([0, 1]ᵈ - k)` is integrable. -/
private theorem integrable_prod_indicator_div_add_mem_Icc {a : ℝ} (ha : 0 < a) (k : d → ℤ)
    (ξ : EuclideanSpace ℝ d) :
    Integrable fun v : EuclideanSpace ℝ d ↦ ∏ j, {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}.indicator
      (fun x ↦ cexp (↑(-2 * π * x * ξ j) * I)) (v j) := by
  refine ((PiLp.volume_preserving_toLp d).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding).1 ?_
  refine Integrable.fintype_prod (μ := fun _ ↦ volume)
    (f := fun j x ↦ {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}.indicator
      (fun x ↦ cexp (↑(-2 * π * x * ξ j) * I)) x) fun j ↦ ?_
  rw [setOf_div_add_mem_Icc_eq ha]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

/-- The integrand of the Fourier transform of `y` times the indicator of the cube
`a ([0, 1]ᵈ - k)` is integrable. -/
private theorem integrable_fourierChar_smul_indicator_cube {a : ℝ} (ha : 0 < a) (k : d → ℤ)
    (y : X) (ξ : EuclideanSpace ℝ d) :
    Integrable fun v : EuclideanSpace ℝ d ↦ 𝐞 (-⟪v, ξ⟫) •
      {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) v := by
  simp_rw [fourierChar_smul_indicator_cube_eq a k y ξ]
  exact (integrable_prod_indicator_div_add_mem_Icc ha k ξ).smul_const y

/-- **The Fourier transform of a vector on a lattice cube.** For `a > 0`, the Fourier transform of
`y` times the indicator of the cube `a ([0, 1]ᵈ - k)` is
`aᵈ ∏ⱼ exp (-π i a ξⱼ) sinc (π a ξⱼ) eₖ (a ξ) y`, where `eₖ` is the Fourier mode of the torus. -/
theorem fourier_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a) (k : d → ℤ) (y : X)
    (ξ : EuclideanSpace ℝ d) :
    𝓕 ({u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator fun _ ↦ y) ξ =
      ((a : ℂ) ^ Fintype.card d *
          (∏ j, cexp (-(π * a * ξ j : ℝ) * I) * Real.sinc (π * a * ξ j)) *
        mFourier k (proj (a • ξ))) • y := by
  rw [Real.fourier_eq]
  simp_rw [fourierChar_smul_indicator_cube_eq a k y ξ]
  rw [integral_smul_const]
  congr 1
  rw [← (PiLp.volume_preserving_toLp d).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : d ↦ ℝ)
    (fun j x ↦ {x : ℝ | x / a + k j ∈ Icc (0 : ℝ) 1}.indicator
      (fun x ↦ cexp (↑(-2 * π * x * ξ j) * I)) x)]
  simp_rw [integral_indicator_div_add_mem_Icc ha]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hproj : proj (a • ξ) = fun j ↦ ((a * ξ j : ℝ) : UnitAddCircle) := by
    ext j
    simp
  rw [hproj, TauCeti.UnitAddTorus.mFourier_coe_apply, Finset.mul_sum, Complex.exp_sum]
  rw [mul_right_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  ring

/-- **The Fourier transform of a function constant on lattice cubes.** For `a > 0` and a finitely
supported family `c : ℤᵈ →₀ X`, the function equal to `c k` on the cube `a ([0, 1]ᵈ - k)` has
Fourier transform `aᵈ ∏ⱼ exp (-π i a ξⱼ) sinc (π a ξⱼ) P (a ξ)`, where
`P = ∑ₖ eₖ • c k` is the trigonometric polynomial on the torus with coefficients `c`. -/
theorem fourier_sum_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a) (c : (d → ℤ) →₀ X)
    (ξ : EuclideanSpace ℝ d) :
    𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) ξ =
      ((a : ℂ) ^ Fintype.card d * ∏ j, cexp (-(π * a * ξ j : ℝ) * I) * Real.sinc (π * a * ξ j)) •
        c.sum fun k y ↦ mFourier k (proj (a • ξ)) • y := by
  have hk (k : d → ℤ) (y : X) : ∫ v, 𝐞 (-⟪v, ξ⟫) •
      {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) v =
      ((a : ℂ) ^ Fintype.card d * ∏ j, cexp (-(π * a * ξ j : ℝ) * I) *
        Real.sinc (π * a * ξ j)) • mFourier k (proj (a • ξ)) • y := by
    rw [← Real.fourier_eq, fourier_indicator_cube ha, mul_smul]
  rw [Real.fourier_eq]
  simp only [Finsupp.sum, Finset.smul_sum]
  rw [integral_finsetSum _ fun k _ ↦ integrable_fourierChar_smul_indicator_cube ha k (c k) ξ]
  simp_rw [hk]

/-- The norm of the Fourier transform of a function constant on the lattice cubes
`a ([0, 1]ᵈ - k)`: `‖𝓕 f (ξ)‖ = aᵈ ∏ⱼ |sinc (π a ξⱼ)| ‖P (a ξ)‖`. -/
theorem norm_fourier_sum_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    (c : (d → ℤ) →₀ X) (ξ : EuclideanSpace ℝ d) :
    ‖𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) ξ‖ =
      a ^ Fintype.card d * (∏ j, |Real.sinc (π * a * ξ j)|) *
        ‖c.sum fun k y ↦ mFourier k (proj (a • ξ)) • y‖ := by
  rw [fourier_sum_indicator_cube ha, norm_smul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha.le, norm_prod]
  simp only [norm_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- Scaling the values of a function constant on lattice cubes scales its Fourier transform. -/
private theorem fourier_sum_indicator_cube_smul (a r : ℝ) (c : (d → ℤ) →₀ X) :
    𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ r • y) u) =
      r • 𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) := by
  have h := VectorFourier.fourierIntegral_const_smul 𝐞 volume (innerₗ (EuclideanSpace ℝ d))
    (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) (r : ℂ)
  rw [Complex.coe_smul, Complex.coe_smul] at h
  refine (congrArg 𝓕 ?_).trans h
  ext u
  simp only [indicator_const_smul_apply, ← Finsupp.smul_sum, Pi.smul_apply]

/-- The trigonometric polynomial `∑ₖ eₖ • c k` on the torus is continuous. -/
private theorem continuous_finsupp_sum_mFourier_smul (c : (d → ℤ) →₀ X) :
    Continuous fun t : UnitAddTorus d ↦ c.sum fun k y ↦ mFourier k t • y := by
  simp only [Finsupp.sum]
  fun_prop

/-- The Fourier transform of a function constant on the lattice cubes `a ([0, 1]ᵈ - k)` is
continuous. -/
private theorem continuous_fourier_sum_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    (r : ℝ) (c : (d → ℤ) →₀ X) :
    Continuous (𝓕 fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
          (fun _ ↦ r • y) u) := by
  rw [fourier_sum_indicator_cube_smul, funext (fourier_sum_indicator_cube ha c)]
  have := Real.continuous_sinc
  have := (continuous_finsupp_sum_mFourier_smul c).comp
    (proj.continuous.comp (continuous_const_smul a))
  exact Continuous.const_smul (by fun_prop) r

/-- **The `L^q` norm of the Fourier transform of a function constant on lattice cubes.** For
`a > 0` and `q > 1`, the integral of `‖𝓕 f‖^q` for the function `f` equal to `c k` on the cube
`a ([0, 1]ᵈ - k)` is `a^((q - 1) d)` times the integral over the unit cube `(0, 1]ᵈ` of
`∏ⱼ H_q(tⱼ) ‖P (t)‖^q`, where `H_q` is the periodized sinc power `TauCeti.sincPeriodicSum q` and
`P = ∑ₖ eₖ • c k` is the trigonometric polynomial on the torus with coefficients `c`. -/
theorem lintegral_rpow_eNorm_fourier_sum_indicator_cube [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    {q : ℝ} (hq : 1 < q) (c : (d → ℤ) →₀ X) :
    ∫⁻ ξ, ‖𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u)
        ξ‖ₑ ^ q =
      ENNReal.ofReal (a ^ ((q - 1) * Fintype.card d)) *
        ∫⁻ v in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1},
          ENNReal.ofReal (∏ j, sincPeriodicSum q (v j)) *
            ‖c.sum fun k y ↦ mFourier k (proj v) • y‖ₑ ^ q := by
  set P : UnitAddTorus d → X := fun t ↦ c.sum fun k y ↦ mFourier k t • y
  have hPc : Continuous P := continuous_finsupp_sum_mFourier_smul c
  -- The integrand, as a function of `η = a ξ`.
  set W : EuclideanSpace ℝ d → ℝ≥0∞ := fun η ↦
    (∏ j, ENNReal.ofReal (|Real.sinc (π * η j)| ^ q)) * ‖P (proj η)‖ₑ ^ q with hW
  have hWm : Measurable W := by
    refine (Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp ?_).mul
      ((hPc.comp proj.continuous).eNorm.measurable.pow_const q)
    exact ((Real.continuous_sinc.comp (continuous_const.mul
      (PiLp.continuous_apply 2 _ j))).abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hpt (ξ : EuclideanSpace ℝ d) : ‖𝓕 (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u)
        ξ‖ₑ ^ q = ENNReal.ofReal (a ^ (q * Fintype.card d)) * W (a • ξ) := by
    -- The real identity `‖𝓕 f ξ‖ ^ q = a ^ (q d) ((∏ⱼ |sinc (π a ξⱼ)| ^ q) ‖P (a ξ)‖ ^ q)`.
    have hreal : (a ^ Fintype.card d * (∏ j, |Real.sinc (π * a * ξ j)|) *
        ‖P (proj (a • ξ))‖) ^ q = a ^ (q * Fintype.card d) *
          ((∏ j, |Real.sinc (π * (a • ξ) j)| ^ q) * ‖P (proj (a • ξ))‖ ^ q) := by
      rw [mul_comm q, Real.rpow_mul ha.le, Real.rpow_natCast,
        Real.finsetProd_rpow _ _ fun j _ ↦ abs_nonneg _]
      simp (disch := positivity) only [Real.mul_rpow, PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      norm_fourier_sum_indicator_cube ha, hreal]
    simp (disch := positivity) only [hW, ENNReal.ofReal_mul, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg]
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by positivity]
  -- Folding `ℝᵈ` onto the unit cube by the periodicity of `P`.
  have hfold (v : EuclideanSpace ℝ d) : ∑' n : d → ℤ, W (v + latticePoint n) =
      ENNReal.ofReal (∏ j, sincPeriodicSum q (v j)) * ‖P (proj v)‖ₑ ^ q := by
    simp only [hW, map_add, TauCeti.UnitAddTorus.proj_latticePoint, add_zero, PiLp.add_apply,
      latticePoint_apply]
    rw [ENNReal.tsum_mul_right, ← ENNReal.prod_tsum fun j (m : ℤ) ↦
      ENNReal.ofReal (|Real.sinc (π * (v j + m))| ^ q),
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ sincPeriodicSum_nonneg q _]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sincPeriodicSum_def, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
      (Real.summable_abs_sinc_pi_mul_add_intCast_rpow hq _)]
  -- Rescaling `ξ ↦ a ξ`.
  have hscale : ∫⁻ ξ, W (a • ξ) = ENNReal.ofReal (|a ^ Fintype.card d|⁻¹) * ∫⁻ η, W η := by
    rw [← lintegral_map hWm (measurable_const_smul a), Measure.map_addHaar_smul volume ha.ne',
      finrank_euclideanSpace, lintegral_smul_measure, smul_eq_mul, abs_inv]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale,
    TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_tsum_add_latticePoint hWm.aemeasurable]
  simp_rw [hfold]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
  congr 3
  ring

/-! ### Comparison with the torus -/

/-- The `L^q` norm of the trigonometric polynomial `∑ₖ eₖ • c k` on the torus, as the `1/q`-th
power of an integral over the unit cube `(0, 1]ᵈ`. -/
private theorem eLpNorm_finsupp_sum_mFourier_smul_eq {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    (c : (d → ℤ) →₀ X) :
    eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun k y ↦ mFourier k t • y) q volume =
      (∫⁻ v in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1},
        ‖c.sum fun k y ↦ mFourier k (proj v) • y‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (continuous_finsupp_sum_mFourier_smul c).aestronglyMeasurable,
    TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_comp_proj fun t ↦
      ‖c.sum fun k y ↦ mFourier k t • y‖ₑ ^ q.toReal]

/-- With values normalized by `a^(-d/p)`, where `1 / p + 1 / q = 1`, the `L^q` norm of the Fourier
transform is the `1/q`-th power of the weighted integral over the unit cube `(0, 1]ᵈ`. -/
private theorem eLpNorm_fourier_sum_indicator_cube_eq [CompleteSpace X]
    {p q : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (hpq : p⁻¹ + q⁻¹ = 1) (hq : 1 < q) (hq_top : q ≠ ∞)
    (c : (d → ℤ) →₀ X) :
    eLpNorm (𝓕 fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
          (fun _ ↦ (a ^ (-(Fintype.card d : ℝ) / p.toReal) : ℝ) • y) u) q volume =
      (∫⁻ v in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1},
        ENNReal.ofReal (∏ j, sincPeriodicSum q.toReal (v j)) *
          ‖c.sum fun k y ↦ mFourier k (proj v) • y‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hq).ne' hq_top
    (continuous_fourier_sum_indicator_cube ha _ c).aestronglyMeasurable]
  congr 1
  have hq' : 1 < q.toReal := by
    simpa using ENNReal.toReal_strict_mono hq_top hq
  have hpq' : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    have hp : p⁻¹ ≠ ∞ := ENNReal.ne_top_left_of_add_eq_one hpq
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
      ← ENNReal.toReal_add hp (ENNReal.inv_ne_top.2 (zero_lt_one.trans hq).ne'), hpq,
      ENNReal.toReal_one]
  have hr : ‖(a ^ (-(Fintype.card d : ℝ) / p.toReal) : ℝ)‖ₑ =
      ENNReal.ofReal (a ^ (-(Fintype.card d : ℝ) / p.toReal)) :=
    Real.eNorm_of_nonneg (by positivity)
  simp only [fourier_sum_indicator_cube_smul, Pi.smul_apply, eNorm_smul, hr,
    ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hq'.le)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top),
    lintegral_rpow_eNorm_fourier_sum_indicator_cube ha hq', ← mul_assoc,
    ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by linarith), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul ha.le,
    ← Real.rpow_add ha]
  have hexp : -(Fintype.card d : ℝ) / p.toReal * q.toReal + (q.toReal - 1) * Fintype.card d =
      0 := by
    rw [div_eq_mul_inv, show p.toReal⁻¹ = 1 - q.toReal⁻¹ by linarith]
    field_simp
    ring
  rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

variable [CompleteSpace X] {p q : ℝ≥0∞}

/-- **Lower bound in the transference between `ℝᵈ` and the torus.** Let `1 / p + 1 / q = 1` with
`1 < q < ∞`, `a > 0`, and let `f` equal `a^(-d/p) c k` on the cube `a ([0, 1]ᵈ - k)`. Then
`C_q^(d/q) ‖P‖_{L^q(𝕋ᵈ)} ≤ ‖𝓕 f‖_{L^q(ℝᵈ)}`, where `P = ∑ₖ eₖ • c k` is the trigonometric
polynomial on the torus with coefficients `c` and `C_q` is `TauCeti.sincLower q`. -/
theorem sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube {a : ℝ} (ha : 0 < a)
    (hpq : p⁻¹ + q⁻¹ = 1) (hq : 1 < q) (hq_top : q ≠ ∞) (c : (d → ℤ) →₀ X) :
    ENNReal.ofReal (sincLower q.toReal ^ ((Fintype.card d : ℝ) / q.toReal)) *
        eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun k y ↦ mFourier k t • y) q volume ≤
      eLpNorm (𝓕 fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
          (fun _ ↦ (a ^ (-(Fintype.card d : ℝ) / p.toReal) : ℝ) • y) u) q volume := by
  have hq' : 1 < q.toReal := by
    simpa using ENNReal.toReal_strict_mono hq_top hq
  have hC := sincLower_pos hq'
  rw [eLpNorm_finsupp_sum_mFourier_smul_eq (zero_lt_one.trans hq).ne' hq_top,
    eLpNorm_fourier_sum_indicator_cube_eq ha hpq hq hq_top,
    div_eq_mul_one_div (Fintype.card d : ℝ), Real.rpow_mul hC.le, Real.rpow_natCast,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.rpow_le_rpow (setLIntegral_mono' ?_ fun v _ ↦ ?_) (by positivity)
  · exact PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Ioc
  · gcongr
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hC.le) fun j _ ↦ sincLower_le_sincPeriodicSum _ _

/-- **Upper bound in the transference between `ℝᵈ` and the torus.** Let `1 / p + 1 / q = 1` with
`2 ≤ q ≤ ∞`, `a > 0`, and let `f` equal `a^(-d/p) c k` on the cube `a ([0, 1]ᵈ - k)`. Then
`‖𝓕 f‖_{L^q(ℝᵈ)} ≤ ‖P‖_{L^q(𝕋ᵈ)}`, where `P = ∑ₖ eₖ • c k` is the trigonometric polynomial on the
torus with coefficients `c`. -/
theorem eLpNorm_fourier_sum_indicator_cube_le {a : ℝ} (ha : 0 < a) (hpq : p⁻¹ + q⁻¹ = 1)
    (hq : 2 ≤ q) (c : (d → ℤ) →₀ X) :
    eLpNorm (𝓕 fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j / a + k j ∈ Icc (0 : ℝ) 1}.indicator
          (fun _ ↦ (a ^ (-(Fintype.card d : ℝ) / p.toReal) : ℝ) • y) u) q volume ≤
      eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun k y ↦ mFourier k t • y) q volume := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · -- The endpoint `p = 1`, `q = ∞`: pointwise, `‖𝓕 f (ξ)‖ = ∏ⱼ |sinc (π a ξⱼ)| ‖P (a ξ)‖`.
    obtain rfl : p = 1 := by simpa using hpq
    rw [eLpNorm_exponent_top (continuous_fourier_sum_indicator_cube ha _ c).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun ξ ↦ ?_)
    refine le_trans ?_ ((continuous_finsupp_sum_mFourier_smul c).continuousAt
      (x := proj (a • ξ))).eNorm_le_eLpNorm_top
    rw [eNorm_le_iff_norm_le, fourier_sum_indicator_cube_smul, Pi.smul_apply, norm_smul,
      norm_fourier_sum_indicator_cube ha, ENNReal.toReal_one, div_one, Real.rpow_neg ha.le,
      Real.rpow_natCast, Real.norm_of_nonneg (by positivity), mul_assoc,
      inv_mul_cancel_left₀ (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_sinc_le_one _)
  have hq1 : 1 < q := lt_of_lt_of_le (by norm_num) hq
  have hq' : 2 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top hq
  rw [eLpNorm_fourier_sum_indicator_cube_eq ha hpq hq1 hq_top,
    eLpNorm_finsupp_sum_mFourier_smul_eq (zero_lt_one.trans hq1).ne' hq_top]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun v ↦ ?_) (by positivity)
  refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)
  exact Finset.prod_le_one₀ (fun j _ ↦ sincPeriodicSum_nonneg _ _)
    fun j _ ↦ sincPeriodicSum_le_one hq' _

end TauCeti
