/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Fourier.Torus.Projection
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Multiplier.Density
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Integral.LatticeRiemannSum

/-!
# Periodic multiplier bounds give Euclidean multiplier bounds

Let `m : ℝᵈ → 𝓛(X, Y)` be strongly continuous off the origin, and let `εₖ → 0` be positive mesh
sizes. Suppose that for every `k` the lattice values `n ↦ m (εₖ n)` define a Fourier multiplier
on the mean-zero trigonometric polynomials of `Lᵖ(𝕋ᵈ; X)` with constant `C`:
`‖∑ₙ eₙ ⊗ m (εₖ n) cₙ‖ₚ ≤ C ‖∑ₙ eₙ ⊗ cₙ‖ₚ` for finitely many nonzero `n`. Then, for `1 < p < ∞`,
`m` is a Fourier multiplier on `Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with the same constant
(`TauCeti.fourierMultiplierBound_of_eLpNorm_sum_mFourier_smul_le`). With constants `Cₖ`
depending on `k`, the Euclidean multiplier norm is at most `liminf Cₖ`
(`TauCeti.fourierMultiplierNorm_le_liminf_of_eLpNorm_sum_mFourier_smul_le`). This is the
converse of the restriction of Euclidean multipliers to the torus.

The tests are smooth compactly supported functions `φ`, which are jointly dense in the inverse
Fourier core (`TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_contDiff_hasCompactSupport`).
Read the torus through representatives in the cube `[-1/(2ε), 1/(2ε)]ᵈ`, scaled by `ε⁻¹`. For small
`ε` the function `φ` lives inside this cube, so it defines a function on the torus with Fourier
coefficients `εᵈ 𝐞(-⟪c, n⟫) 𝓕 φ (ε n)`, where `c = (1/2, …, 1/2)`; these are absolutely summable,
and the Fourier series is that function. Applying the lattice symbol to the coefficients gives
the series which, read in the same coordinates, is the Riemann sum
`εᵈ ∑ₙ 𝐞 ⟪ε n, y⟫ m (ε n) (𝓕 φ (ε n))` of the inverse Fourier integral of `m 𝓕 φ`. As `ε → 0`
these Riemann sums converge pointwise (`TauCeti.tendsto_pow_smul_tsum_comp_smul_latticePoint`),
so Fatou's lemma compares `‖𝓕⁻ (m 𝓕 φ)‖ₚ` with the rescaled torus norms. The torus norms scale
by `ε^(d/p)`, while the zero Fourier modes removed for the mean-zero tests have size of order
`εᵈ`, which is negligible exactly because `p > 1`.

## Main results

* `TauCeti.fourierMultiplierBound_of_eLpNorm_sum_mFourier_smul_le`: a uniform bound on the
  mean-zero torus multipliers at mesh sizes `εₖ → 0` is a Euclidean multiplier bound.
* `TauCeti.fourierMultiplierNorm_le_liminf_of_eLpNorm_sum_mFourier_smul_le`: the Euclidean
  multiplier norm is at most the `liminf` of the torus constants.

## References

* K. de Leeuw, *On Lᵖ multipliers*, Ann. of Math. (2) 81 (1965), 364–379.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter VII, Theorem 3.8.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.7.
-/

public section

open MeasureTheory Filter Set
open _root_.UnitAddTorus
open TauCeti.UnitAddTorus
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {d : Type*} [Fintype d]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {m : EuclideanSpace ℝ d → X →L[ℂ] Y} {p : ℝ≥0∞}

/-! ### Consequences of the torus hypothesis for the symbol -/

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A constant function on the torus has `Lᵖ` norm equal to the norm of its value. -/
private theorem eLpNorm_const_unitAddTorus {Z : Type*} [NormedAddCommGroup Z] (hp0 : p ≠ 0)
    (z : Z) : eLpNorm (fun _ : UnitAddTorus d ↦ z) p volume = ‖z‖ₑ := by
  rw [eLpNorm_const z hp0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
    mul_one]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A mean-zero torus multiplier bound at mesh `ε` bounds each lattice value at a nonzero point. -/
private theorem norm_apply_le_of_eLpNorm_sum_le (hp : p ≠ 0) {ε : ℝ} {C : ℝ≥0}
    (hC : ∀ s : Finset (d → ℤ), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (ε • latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
    {n : d → ℤ} (hn : n ≠ 0) (x : X) : ‖m (ε • latticePoint n) x‖ ≤ C * ‖x‖ := by
  have h := hC {n} (by simpa using hn.symm) fun _ ↦ x
  simp only [Finset.sum_singleton, eLpNorm_mFourier_smul hp] at h
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
  exact_mod_cast h

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Uniform mean-zero torus multiplier bounds at mesh sizes `εₖ → 0` bound a symbol, strongly
continuous off the origin, at every nonzero point: the dilated lattices `εₖ ℤᵈ` accumulate at
every point. -/
private theorem norm_le_of_eLpNorm_sum_le (hp : p ≠ 0) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {C : ℝ≥0}
    (hC : ∀ k (s : Finset (d → ℤ)), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (ε k • latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
    {ξ : EuclideanSpace ℝ d} (hξ : ξ ≠ 0) : ‖m ξ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun x ↦ ?_
  have hR : Tendsto (fun k ↦ (ε k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hε0, .of_forall hε⟩)
  have hq : Tendsto (fun k ↦ ε k • latticePoint fun i ↦ ⌊(ε k)⁻¹ * ξ i⌋) atTop (𝓝 ξ) := by
    simpa only [inv_inv] using tendsto_inv_smul_latticePoint_floor hR ξ
  have hU : ({0}ᶜ : Set (EuclideanSpace ℝ d)) ∈ 𝓝 ξ := isOpen_compl_singleton.mem_nhds hξ
  refine le_of_tendsto (((hm x).continuousAt hU).tendsto.comp hq).norm
    ((hq.eventually hU).mono fun k hk ↦ norm_apply_le_of_eLpNorm_sum_le hp (hC k) ?_ x)
  rintro h
  apply hk
  simp only [h, mem_singleton_iff]
  ext i
  simp

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A symbol strongly continuous off the origin and bounded there is a Fourier symbol. -/
private theorem isFourierSymbol_of_continuousOn [Nonempty d]
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {C : ℝ} (hb : ∀ ξ ≠ 0, ‖m ξ‖ ≤ C) :
    IsFourierSymbol volume m :=
  isFourierSymbol_iff.mpr ⟨⟨C, (Measure.ae_ne volume 0).mono hb⟩, fun x ↦ by
    simpa only [restrict_compl_singleton] using
      (hm x).aestronglyMeasurable (μ := volume) (measurableSet_singleton 0).compl⟩

/-! ### Passing the torus hypothesis to absolutely convergent series -/

/-- A mean-zero torus multiplier bound on trigonometric polynomials passes to absolutely
convergent trigonometric series without zero mode. -/
private theorem eLpNorm_tsum_le_of_eLpNorm_sum_le [Fact (1 ≤ p)] {ε : ℝ} {C : ℝ≥0}
    (hC : ∀ s : Finset (d → ℤ), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (ε • latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
    {c : (d → ℤ) → X} (hc : Summable fun n ↦ ‖c n‖)
    (hmc : Summable fun n ↦ ‖m (ε • latticePoint n) (c n)‖) (hc0 : c 0 = 0) :
    eLpNorm (fun t ↦ ∑' n, mFourier n t • m (ε • latticePoint n) (c n)) p volume ≤
      C * eLpNorm (fun t ↦ ∑' n, mFourier n t • c n) p volume := by
  refine le_of_tendsto_of_tendsto' (tendsto_eLpNorm_sum_mFourier_smul hmc)
    (ENNReal.Tendsto.const_mul (tendsto_eLpNorm_sum_mFourier_smul hc) (.inr ENNReal.coe_ne_top))
    fun s ↦ ?_
  -- The zero mode carries nothing, so `s` may be replaced by `s.erase 0`.
  have h := hC (s.erase 0) (Finset.notMem_erase 0 s) c
  have h₁ : (fun t ↦ ∑ n ∈ s.erase 0, mFourier n t • m (ε • latticePoint n) (c n)) =
      fun t ↦ ∑ n ∈ s, mFourier n t • m (ε • latticePoint n) (c n) :=
    funext fun t ↦ Finset.sum_erase s (by simp [hc0])
  have h₂ : (fun t ↦ ∑ n ∈ s.erase 0, mFourier n t • c n) = fun t ↦ ∑ n ∈ s, mFourier n t • c n :=
    funext fun t ↦ Finset.sum_erase s (by simp [hc0])
  rwa [h₁, h₂] at h

/-! ### The torus read as a large cube -/

section Cube

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Read through the representatives of the torus in the cube `[-1/(2ε), 1/(2ε)]ᵈ`, scaled by
`ε⁻¹`, the trigonometric series with coefficients `εᵈ 𝐞(-⟪c, n⟫) b (ε n)`, `c = (1/2, …, 1/2)`,
is the Riemann sum `εᵈ ∑ₙ 𝐞 ⟪ε n, y⟫ b (ε n)`. -/
private theorem tsum_mFourier_smul_eq {ε : ℝ} (hε : 0 < ε) (b : EuclideanSpace ℝ d → Z)
    (t : UnitAddTorus d) :
    ∑' n, mFourier n t • ((ε ^ Fintype.card d : ℝ) •
        (𝐞 (-⟪WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), latticePoint n⟫) : ℂ) • b (ε • latticePoint n)) =
      (ε ^ Fintype.card d : ℝ) • ∑' n, (𝐞 ⟪ε • latticePoint n,
        ε⁻¹ • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))⟫ : ℂ) •
          b (ε • latticePoint n) := by
  set c : EuclideanSpace ℝ d := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  rw [← tsum_const_smul'']
  refine tsum_congr fun n ↦ ?_
  have hm : mFourier n t = 𝐞 ⟪toEuclideanSpaceIoc t, latticePoint n⟫ := by
    rw [← mFourier_proj, proj_toEuclideanSpaceIoc]
  have harg : ⟪toEuclideanSpaceIoc t, latticePoint n⟫ + -⟪c, latticePoint n⟫ =
      ⟪ε • latticePoint n, ε⁻¹ • (toEuclideanSpaceIoc t - c)⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul,
      inner_sub_right, real_inner_comm (latticePoint n), real_inner_comm (latticePoint n)]
    ring
  rw [hm, smul_comm ((𝐞 _ : Circle) : ℂ) (ε ^ Fintype.card d : ℝ), smul_smul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, harg]

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace ℂ Z] in
/-- A continuous function on `ℝᵈ` vanishing outside the ball of radius `ρ ≤ 1/(2ε)` is unchanged by
the cut-off to the cube `[-1/(2ε), 1/(2ε)]ᵈ`. -/
private theorem indicator_cube_eq_self {φ : EuclideanSpace ℝ d → Z} {ρ ε : ℝ}
    (hρ : ρ ≤ ε⁻¹ / 2) (hsupp : ∀ v, ρ < ‖v‖ → φ v = 0) :
    {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-(ε⁻¹ / 2)) (ε⁻¹ / 2)}.indicator φ = φ := by
  refine indicator_eq_self.2 fun v hv ↦ fun i ↦ ?_
  have hv' : ‖v‖ ≤ ρ := not_lt.1 fun h ↦ hv (hsupp v h)
  have hi : |v i| ≤ ε⁻¹ / 2 := ((Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le v i).trans hv')).trans hρ
  exact abs_le.1 hi

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The Fourier coefficients of a compactly supported function `φ` read on the torus as the cube
`[-1/(2ε), 1/(2ε)]ᵈ` are `εᵈ 𝐞(-⟪c, n⟫) 𝓕 φ (ε n)`. -/
private theorem mFourierCoeff_comp_inv_smul_sub {φ : EuclideanSpace ℝ d → Z}
    (hφ : AEStronglyMeasurable φ volume) {ρ ε : ℝ} (hε : 0 < ε) (hρ : ρ ≤ ε⁻¹ / 2)
    (hsupp : ∀ v, ρ < ‖v‖ → φ v = 0) (n : d → ℤ) :
    mFourierCoeff (fun t ↦ φ (ε⁻¹ • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))))
        n =
      (ε ^ Fintype.card d : ℝ) • (𝐞 (-⟪WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), latticePoint n⟫) : ℂ) •
        𝓕 φ (ε • latticePoint n) := by
  rw [mFourierCoeff_comp_smul_toEuclideanSpaceIoc_sub hφ (inv_pos.2 hε),
    indicator_cube_eq_self hρ hsupp, inv_pow, inv_inv, inv_inv]

omit [CompleteSpace X] [CompleteSpace Y] [NormedSpace ℂ Z] in
/-- The `Lᵖ` norm on the torus of a function read through the cube `[-1/(2ε), 1/(2ε)]ᵈ` is
`ε^(d/p)` times its `Lᵖ` norm on the cube. -/
private theorem eLpNorm_comp_inv_smul_sub {f : EuclideanSpace ℝ d → Z}
    (hf : AEStronglyMeasurable f volume) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun t ↦ f (ε⁻¹ • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)))) p
        volume =
      ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 / p).toReal *
        eLpNorm f p
          (volume.restrict {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-(ε⁻¹ / 2)) (ε⁻¹ / 2)}) := by
  rw [eLpNorm_comp_smul_toEuclideanSpaceIoc_sub hf (inv_pos.2 hε), inv_pow, inv_inv]

end Cube

/-! ### The estimate at one mesh size -/

/-- The Riemann sum `εᵈ ∑ₙ 𝐞 ⟪ε n, y⟫ b (ε n)` of the inverse Fourier integral of `b` at `y`. -/
private noncomputable def riemannFourierInv {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (ε : ℝ) (b : EuclideanSpace ℝ d → Z) (y : EuclideanSpace ℝ d) : Z :=
  (ε ^ Fintype.card d : ℝ) • ∑' n : d → ℤ, (𝐞 ⟪ε • latticePoint n, y⟫ : ℂ) • b (ε • latticePoint n)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The Riemann sums of an inverse Fourier integral are continuous when the samples are absolutely
summable. -/
private theorem continuous_riemannFourierInv {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [CompleteSpace Z] {ε : ℝ} {b : EuclideanSpace ℝ d → Z}
    (hb : Summable fun n : d → ℤ ↦ ‖b (ε • latticePoint n)‖) :
    Continuous (riemannFourierInv ε b) :=
  continuous_const.smul (continuous_tsum (fun n ↦ by fun_prop) hb fun n y ↦ by simp [norm_smul])

/-- The Fourier coefficients `εᵈ 𝐞(-⟪c, n⟫) b (ε n)`, `c = (1/2, …, 1/2)`, of a function `b` on
`ℝᵈ` read on the torus as the cube `[-1/(2ε), 1/(2ε)]ᵈ`. -/
private noncomputable def cubeCoeff {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (ε : ℝ)
    (b : EuclideanSpace ℝ d → Z) (n : d → ℤ) : Z :=
  (ε ^ Fintype.card d : ℝ) •
    (𝐞 (-⟪WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), latticePoint n⟫) : ℂ) • b (ε • latticePoint n)

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem norm_cubeCoeff {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {ε : ℝ}
    (hε : 0 < ε) (b : EuclideanSpace ℝ d → Z) (n : d → ℤ) :
    ‖cubeCoeff ε b n‖ = ε ^ Fintype.card d * ‖b (ε • latticePoint n)‖ := by
  simp [cubeCoeff, norm_smul, abs_of_pos hε]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem cubeCoeff_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (ε : ℝ)
    (b : EuclideanSpace ℝ d → Z) : cubeCoeff ε b 0 = (ε ^ Fintype.card d : ℝ) • b 0 := by
  have hlp0 : latticePoint (0 : d → ℤ) = 0 := by ext; simp
  simp only [cubeCoeff, hlp0, smul_zero, inner_zero_right, neg_zero, AddChar.map_zero_eq_one,
    Circle.coe_one, one_smul]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The lattice symbol applied to the cube coefficients of `b` gives the cube coefficients of
`ξ ↦ m ξ (b ξ)`. -/
private theorem apply_cubeCoeff (ε : ℝ) (b : EuclideanSpace ℝ d → X) (n : d → ℤ) :
    m (ε • latticePoint n) (cubeCoeff ε b n) = cubeCoeff ε (fun ξ ↦ m ξ (b ξ)) n := by
  rw [cubeCoeff, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul, cubeCoeff]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The trigonometric series with the cube coefficients of `b`, read through the cube
`[-1/(2ε), 1/(2ε)]ᵈ`, is the Riemann sum of the inverse Fourier integral of `b`; its `Lᵖ` norm on
the torus is `ε^(d/p)` times the `Lᵖ` norm of the Riemann sum on the cube. -/
private theorem eLpNorm_tsum_mFourier_smul_cubeCoeff {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [CompleteSpace Z] {ε : ℝ} (hε : 0 < ε) {b : EuclideanSpace ℝ d → Z}
    (hb : Summable fun n : d → ℤ ↦ ‖b (ε • latticePoint n)‖) :
    eLpNorm (fun t ↦ ∑' n, mFourier n t • cubeCoeff ε b n) p volume =
      ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 / p).toReal *
        eLpNorm (riemannFourierInv ε b) p
          (volume.restrict {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-(ε⁻¹ / 2)) (ε⁻¹ / 2)}) := by
  have h : (fun t ↦ ∑' n, mFourier n t • cubeCoeff ε b n) = fun t ↦ riemannFourierInv ε b
      (ε⁻¹ • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))) := by
    ext t
    exact tsum_mFourier_smul_eq hε b t
  rw [h]
  exact eLpNorm_comp_inv_smul_sub (continuous_riemannFourierInv hb).aestronglyMeasurable hε

omit [CompleteSpace Y] in
/-- For `φ` continuous with compact support in the ball of radius `ρ ≤ 1/(2ε)`, with absolutely
summable samples `𝓕 φ (ε n)`, the trigonometric series with the cube coefficients of `𝓕 φ` is `φ`
read on the torus, so its `Lᵖ` norm is `ε^(d/p) ‖φ‖ₚ`. -/
private theorem eLpNorm_tsum_mFourier_smul_cubeCoeff_fourier {ε : ℝ} (hε : 0 < ε)
    {φ : EuclideanSpace ℝ d → X} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {ρ : ℝ}
    (hρ : ρ ≤ ε⁻¹ / 2) (hsupp : ∀ v, ρ < ‖v‖ → φ v = 0)
    (hsum : Summable fun n : d → ℤ ↦ ‖𝓕 φ (ε • latticePoint n)‖) :
    eLpNorm (fun t ↦ ∑' n, mFourier n t • cubeCoeff ε (𝓕 φ) n) p volume =
      ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 / p).toReal * eLpNorm φ p volume := by
  have hsa : Summable fun n ↦ ‖cubeCoeff ε (𝓕 φ) n‖ := by
    simpa only [norm_cubeCoeff hε] using hsum.mul_left _
  -- By uniqueness of Fourier coefficients the series is `φ` read on the torus.
  have hae : (fun t ↦ ∑' n, mFourier n t • cubeCoeff ε (𝓕 φ) n) =ᵐ[volume]
      fun t ↦ φ (ε⁻¹ • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))) := by
    obtain ⟨K, hK⟩ := hφ.bounded_above_of_compact_support hφc
    refine ((continuous_tsum_mFourier_smul hsa).integrable_of_hasCompactSupport
      (.of_compactSpace _)).ae_eq_of_forall_mFourierCoeff_eq
      ((memLp_top_of_bound (hφ.comp_aestronglyMeasurable
        (measurable_smul_toEuclideanSpaceIoc_sub (d := d) ε⁻¹).aestronglyMeasurable) K
        (.of_forall fun t ↦ hK _)).integrable le_top) fun n ↦ ?_
    rw [mFourierCoeff_tsum_mFourier_smul hsa,
      mFourierCoeff_comp_inv_smul_sub hφ.aestronglyMeasurable hε hρ hsupp, cubeCoeff]
  rw [eLpNorm_congr_ae hae, eLpNorm_comp_inv_smul_sub hφ.aestronglyMeasurable hε,
    ← eLpNorm_indicator_eq_eLpNorm_restrict
      (PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    indicator_cube_eq_self hρ hsupp]

/-- **Removing the zero mode.** If the lattice values of `m` satisfy a mean-zero torus multiplier
bound with constant `C` at mesh `ε`, then for absolutely summable coefficients `a` the series
`∑ₙ eₙ ⊗ m (ε n) aₙ` has `Lᵖ` norm at most `C (‖∑ₙ eₙ ⊗ aₙ‖ₚ + ‖a₀‖) + ‖m 0 a₀‖`. -/
private theorem eLpNorm_tsum_le_add_of_eLpNorm_sum_le (hp : 1 ≤ p) (hp0 : p ≠ 0) {ε : ℝ} {C : ℝ≥0}
    (hC : ∀ s : Finset (d → ℤ), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (ε • latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
    {a : (d → ℤ) → X} (ha : Summable fun n ↦ ‖a n‖)
    (hma : Summable fun n ↦ ‖m (ε • latticePoint n) (a n)‖) :
    eLpNorm (fun t ↦ ∑' n, mFourier n t • m (ε • latticePoint n) (a n)) p volume ≤
      C * (eLpNorm (fun t ↦ ∑' n, mFourier n t • a n) p volume + ‖a 0‖ₑ) +
        ‖m (ε • latticePoint 0) (a 0)‖ₑ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  -- The coefficients with the zero mode removed.
  have hwa' (n : d → ℤ) : m (ε • latticePoint n) (if n = 0 then 0 else a n) =
      if n = 0 then 0 else m (ε • latticePoint n) (a n) := by
    by_cases hn : n = 0 <;> simp [hn]
  have ha' : Summable fun n ↦ ‖if n = 0 then 0 else a n‖ :=
    ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  have hma' : Summable fun n ↦ ‖m (ε • latticePoint n) (if n = 0 then 0 else a n)‖ :=
    hma.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [hwa']; by_cases hn : n = 0 <;> simp [hn]
  have hmz := eLpNorm_tsum_le_of_eLpNorm_sum_le hC ha' hma' (by simp)
  have hU : (fun t ↦ ∑' n, mFourier n t • (if n = 0 then 0 else a n)) =
      fun t ↦ (∑' n, mFourier n t • a n) - a 0 :=
    funext (tsum_mFourier_smul_ite_eq_sub ha)
  have hW : (fun t ↦ ∑' n, mFourier n t • m (ε • latticePoint n) (if n = 0 then 0 else a n)) =
      fun t ↦ (∑' n, mFourier n t • m (ε • latticePoint n) (a n)) -
        m (ε • latticePoint 0) (a 0) := by
    funext t
    rw [← tsum_mFourier_smul_ite_eq_sub hma t]
    exact tsum_congr fun n ↦ by rw [hwa']
  rw [hU, hW] at hmz
  calc eLpNorm (fun t ↦ ∑' n, mFourier n t • m (ε • latticePoint n) (a n)) p volume
      ≤ eLpNorm (fun t ↦ (∑' n, mFourier n t • m (ε • latticePoint n) (a n)) -
            m (ε • latticePoint 0) (a 0)) p volume +
          eLpNorm (fun _ : UnitAddTorus d ↦ m (ε • latticePoint 0) (a 0)) p volume := by
        refine (eLpNorm_add_le hp).trans_eq' ?_
        congr 1
        ext t
        rw [Pi.add_apply, sub_add_cancel]
    _ ≤ C * eLpNorm (fun t ↦ (∑' n, mFourier n t • a n) - a 0) p volume +
          ‖m (ε • latticePoint 0) (a 0)‖ₑ := by
        rw [eLpNorm_const_unitAddTorus hp0]
        exact add_le_add hmz le_rfl
    _ ≤ C * (eLpNorm (fun t ↦ ∑' n, mFourier n t • a n) p volume + ‖a 0‖ₑ) +
          ‖m (ε • latticePoint 0) (a 0)‖ₑ := by
        rw [← eLpNorm_const_unitAddTorus (d := d) hp0 (a 0)]
        gcongr
        exact eLpNorm_sub_le hp

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem eNorm_pow_smul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {ε : ℝ}
    (hε : 0 < ε) (z : Z) :
    ‖(ε ^ Fintype.card d : ℝ) • z‖ₑ = ENNReal.ofReal (ε ^ Fintype.card d) * ‖z‖ₑ := by
  rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (pow_nonneg hε.le _)]

/-- **The estimate at one mesh size.** Let `φ` be continuous with compact support in the ball of
radius `ρ ≤ 1/(2ε)`, with absolutely summable samples `𝓕 φ (ε n)`, and let the lattice values of
`m` satisfy a mean-zero torus multiplier bound with constant `C` at mesh `ε`. Then, on the cube
`[-1/(2ε), 1/(2ε)]ᵈ`, the Riemann sum of `𝓕⁻ (m 𝓕 φ)` has `Lᵖ` norm at most `C ‖φ‖ₚ` plus
`ε^(d (1 - 1/p))` times a constant, the contribution of the zero Fourier mode. -/
private theorem eLpNorm_riemannFourierInv_le (hp : 1 ≤ p) (hp0 : p ≠ 0) {ε : ℝ}
    (hε : 0 < ε) {C B : ℝ≥0}
    (hC : ∀ s : Finset (d → ℤ), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (ε • latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) {φ : EuclideanSpace ℝ d → X} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : ρ ≤ ε⁻¹ / 2) (hsupp : ∀ v, ρ < ‖v‖ → φ v = 0)
    (hsum : Summable fun n : d → ℤ ↦ ‖𝓕 φ (ε • latticePoint n)‖) :
    eLpNorm (riemannFourierInv ε fun ξ ↦ m ξ (𝓕 φ ξ)) p
        (volume.restrict {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-(ε⁻¹ / 2)) (ε⁻¹ / 2)}) ≤
      C * eLpNorm φ p volume + ENNReal.ofReal (ε ^ Fintype.card d) ^ (1 - 1 / p.toReal) *
        (C * ‖𝓕 φ 0‖ₑ + ‖m 0 (𝓕 φ 0)‖ₑ) := by
  set e : ℝ≥0∞ := ENNReal.ofReal (ε ^ Fintype.card d) with he_def
  set F : ℝ≥0∞ := e ^ (1 / p).toReal
  set e' : ℝ≥0∞ := e ^ (1 - 1 / p.toReal)
  have he0 : e ≠ 0 := by simpa [e] using pow_pos hε (Fintype.card d)
  have hsa : Summable fun n ↦ ‖cubeCoeff ε (𝓕 φ) n‖ := by
    simpa only [norm_cubeCoeff hε] using hsum.mul_left _
  have hb : Summable fun n : d → ℤ ↦ ‖m (ε • latticePoint n) (𝓕 φ (ε • latticePoint n))‖ :=
    (hsum.mul_left (B : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      (m _).le_of_opNorm_le (hB _) _
  have hma : Summable fun n ↦ ‖m (ε • latticePoint n) (cubeCoeff ε (𝓕 φ) n)‖ := by
    simpa only [apply_cubeCoeff, norm_cubeCoeff hε] using hb.mul_left _
  have hzero := eLpNorm_tsum_le_add_of_eLpNorm_sum_le hp hp0 hC hsa hma
  simp only [apply_cubeCoeff] at hzero
  rw [cubeCoeff_zero, cubeCoeff_zero, eNorm_pow_smul hε, eNorm_pow_smul hε] at hzero
  rw [eLpNorm_tsum_mFourier_smul_cubeCoeff hε hb,
    eLpNorm_tsum_mFourier_smul_cubeCoeff_fourier hε hφ hφc hρ hsupp hsum] at hzero
  rw [← he_def] at hzero
  -- `F ‖S‖ ≤ C (F ‖φ‖ + e ‖𝓕 φ 0‖) + e ‖m 0 (𝓕 φ 0)‖` with `e = F e'`; divide by `F`.
  have hsplitE : F * e' = e := by
    have h : e ^ (1 / p).toReal * e ^ (1 - 1 / p.toReal) = e := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ← ENNReal.rpow_add _ _ he0 ENNReal.ofReal_ne_top,
        add_sub_cancel, ENNReal.rpow_one]
    exact h
  have hF0 : F ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 he0) ENNReal.ofReal_ne_top).ne'
  have hFtop : F ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have key : C * (F * eLpNorm φ p volume + e * ‖𝓕 φ 0‖ₑ) + e * ‖m 0 (𝓕 φ 0)‖ₑ =
      F * (C * eLpNorm φ p volume + e' * (C * ‖𝓕 φ 0‖ₑ + ‖m 0 (𝓕 φ 0)‖ₑ)) := by
    rw [← hsplitE]
    ring
  exact (ENNReal.mul_le_mul_iff_right hF0 hFtop).1 (hzero.trans_eq key)

/-! ### The estimate for one test function -/

omit [CompleteSpace X] in
/-- The Riemann sums of the inverse Fourier integral of `m a` converge pointwise as the mesh tends
to `0`, for `m` strongly continuous off the origin and bounded, and `a` continuous with decay
`(1 + ‖ξ‖) ^ (-r)`, `r > d`. -/
private theorem tendsto_riemannFourierInv_fourierInv [Nonempty d]
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {B : ℝ≥0} (hB : ∀ ξ, ‖m ξ‖ ≤ B)
    {a : EuclideanSpace ℝ d → X} (ha : Continuous a) {A r : ℝ} (hr : (Fintype.card d : ℝ) < r)
    (hA : ∀ ξ, ‖a ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-r)) (y : EuclideanSpace ℝ d) :
    Tendsto (fun ε ↦ riemannFourierInv ε (fun ξ ↦ m ξ (a ξ)) y) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun ξ ↦ m ξ (a ξ)) y)) := by
  have hG := tendsto_pow_smul_tsum_comp_smul_latticePoint
    (G := fun ξ ↦ (𝐞 ⟪ξ, y⟫ : ℂ) • m ξ (a ξ)) (A := B * A) ?_ hr ?_
  · simpa only [riemannFourierInv, Real.fourierInv_eq, Circle.smul_def] using hG
  · refine (Measure.ae_ne volume 0).mono fun ξ hξ ↦ ?_
    have he : Continuous fun ξ : EuclideanSpace ℝ d ↦ ((𝐞 ⟪ξ, y⟫ : Circle) : ℂ) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
    have hc : ContinuousOn (fun ξ ↦ m ξ (a ξ)) {0}ᶜ :=
      AddMonoidHomClass.continuousOn_apply_of_bound hm
        (fun ξ _ x ↦ (m ξ).le_of_opNorm_le (hB ξ) x) ha.continuousOn
    exact he.continuousAt.smul (hc.continuousAt (isOpen_compl_singleton.mem_nhds hξ))
  · intro ξ
    rw [norm_smul, Circle.norm_coe, one_mul, mul_assoc]
    exact ((m ξ).le_of_opNorm_le (hB ξ) _).trans (mul_le_mul_of_nonneg_left (hA ξ) B.coe_nonneg)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- For `p > 1` and mesh sizes `εₖ → 0`, the factor `(εₖᵈ)^(1 - 1/p)` tends to `0`. -/
private theorem tendsto_ofReal_pow_rpow [Nonempty d] (hp1 : 1 < p) (hp : p ≠ ∞) {ε : ℕ → ℝ}
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ENNReal.ofReal (ε k ^ Fintype.card d) ^ (1 - 1 / p.toReal)) atTop (𝓝 0) := by
  have he : Tendsto (fun k ↦ ENNReal.ofReal (ε k ^ Fintype.card d)) atTop (𝓝 0) := by
    simpa [zero_pow Fintype.card_ne_zero] using ENNReal.tendsto_ofReal (hε0.pow (Fintype.card d))
  have hpos : 0 < 1 - 1 / p.toReal := by
    have : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
    rw [sub_pos, div_lt_one (by linarith)]
    exact this
  have h := ((ENNReal.continuous_rpow_const (y := 1 - 1 / p.toReal)).tendsto 0).comp he
  rw [ENNReal.zero_rpow_of_pos hpos] at h
  exact h

omit [CompleteSpace X] in
/-- **Fatou's lemma along the exhausting cubes.** If the Riemann sums `riemannFourierInv εₖ b`
converge pointwise to `T` as `εₖ → 0⁺`, and their `Lᵖ` norms on the cubes
`[-1/(2εₖ), 1/(2εₖ)]ᵈ` are eventually bounded by `uₖ → L`, then `‖T‖ₚ ≤ L`. -/
private theorem eLpNorm_le_of_tendsto_riemannFourierInv {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝[>] 0)) {b : EuclideanSpace ℝ d → Y}
    (hb : ∀ k, Summable fun n : d → ℤ ↦ ‖b (ε k • latticePoint n)‖)
    {T : EuclideanSpace ℝ d → Y}
    (hT : ∀ y, Tendsto (fun k ↦ riemannFourierInv (ε k) b y) atTop (𝓝 (T y)))
    {u : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hu : Tendsto u atTop (𝓝 L))
    (hbound : ∀ᶠ k in atTop, eLpNorm (riemannFourierInv (ε k) b) p
      (volume.restrict {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-((ε k)⁻¹ / 2)) ((ε k)⁻¹ / 2)}) ≤
        u k) :
    eLpNorm T p volume ≤ L := by
  set cube : ℕ → Set (EuclideanSpace ℝ d) :=
    fun k ↦ {y | ∀ i, y i ∈ Icc (-((ε k)⁻¹ / 2)) ((ε k)⁻¹ / 2)}
  have hcube (k : ℕ) : MeasurableSet (cube k) :=
    PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Icc
  have hR : Tendsto (fun k ↦ (ε k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hε
  -- The cut-off Riemann sums still converge pointwise, since the cubes exhaust `ℝᵈ`.
  have hind (y : EuclideanSpace ℝ d) :
      Tendsto (fun k ↦ (cube k).indicator (riemannFourierInv (ε k) b) y) atTop (𝓝 (T y)) := by
    refine (hT y).congr' ((hR.eventually_ge_atTop (2 * ‖y‖)).mono fun k hk ↦ ?_)
    refine (indicator_of_mem (fun i ↦ ?_) _).symm
    have hi := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le y i)
    exact abs_le.1 (by linarith)
  have hmeas (k : ℕ) : AEStronglyMeasurable ((cube k).indicator (riemannFourierInv (ε k) b))
      volume :=
    (continuous_riemannFourierInv (hb k)).aestronglyMeasurable.indicator (hcube k)
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) hmeas _
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas (.of_forall hind)) (.of_forall hind)
  simp only [eLpNorm_indicator_eq_eLpNorm_restrict (hcube _).nullMeasurableSet] at hfatou
  exact hfatou.trans ((liminf_le_liminf hbound).trans_eq hu.liminf_eq)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The Fourier transform of a smooth compactly supported function on `ℝᵈ` is continuous and decays
like `(1 + ‖ξ‖) ^ (-(d + 1))`. -/
private theorem exists_norm_fourier_le {φ : EuclideanSpace ℝ d → X}
    (hφd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Continuous (𝓕 φ) ∧ ∃ A : ℝ, ∀ ξ,
      ‖𝓕 φ ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-((Fintype.card d + 1 : ℕ) : ℝ)) := by
  set ψ : 𝓢(EuclideanSpace ℝ d, X) := 𝓕 (hφc.toSchwartzMap hφd)
  have hψ : ⇑ψ = 𝓕 φ := by
    rw [SchwartzMap.fourier_coe, funext (hφc.toSchwartzMap_toFun hφd)]
  obtain ⟨A, -, hA⟩ :=
    ψ.exists_norm_le_mul_one_add_norm_pow_inv (E' := EuclideanSpace ℝ d) (Fintype.card d + 1)
  refine ⟨hψ ▸ ψ.continuous, A, fun ξ ↦ ?_⟩
  have h := hA 1 ξ ξ (by rw [one_mul])
  rw [one_pow, mul_one, hψ] at h
  rwa [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- **The estimate for one test function.** Uniform mean-zero torus multiplier bounds with
constant `C` at mesh sizes `εₖ → 0` give `‖𝓕⁻ (m 𝓕 φ)‖ₚ ≤ C ‖φ‖ₚ` for every smooth compactly
supported `φ`, when `1 < p < ∞`. -/
private theorem eLpNorm_fourierInv_apply_fourier_le [Nonempty d] (hp1 : 1 < p) (hp : p ≠ ∞)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {C : ℝ≥0}
    (hC : ∀ k (s : Finset (d → ℤ)), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (ε k • latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
    {φ : EuclideanSpace ℝ d → X} (hφd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (𝓕 φ ξ))) p volume ≤ C * eLpNorm φ p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  -- The symbol is bounded by `C` off the origin, and by `B = max C ‖m 0‖` everywhere.
  have hbC : ∀ ξ ≠ 0, ‖m ξ‖ ≤ C := fun ξ hξ ↦ norm_le_of_eLpNorm_sum_le hp0 hε hε0 hm hC hξ
  set B : ℝ≥0 := max C ‖m 0‖₊
  have hB : ∀ ξ, ‖m ξ‖ ≤ B := fun ξ ↦ by
    by_cases hξ : ξ = 0
    · rw [hξ, ← coe_nnNorm]
      exact_mod_cast le_max_right _ _
    · exact (hbC ξ hξ).trans (by exact_mod_cast le_max_left _ _)
  -- `𝓕 φ` decays fast enough for the lattice sums, and `φ` vanishes outside a ball.
  obtain ⟨hψ, A, hdecay⟩ := exists_norm_fourier_le hφd hφc
  have hr : (Fintype.card d : ℝ) < ((Fintype.card d + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_self _
  have hsum (k : ℕ) : Summable fun n : d → ℤ ↦ ‖𝓕 φ (ε k • latticePoint n)‖ :=
    summable_norm_comp_smul_latticePoint hr hdecay (hε k)
  have hb (k : ℕ) :
      Summable fun n : d → ℤ ↦ ‖m (ε k • latticePoint n) (𝓕 φ (ε k • latticePoint n))‖ :=
    ((hsum k).mul_left (B : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      (m _).le_of_opNorm_le (hB _) _
  obtain ⟨ρ, hρ⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  have hsupp (v : EuclideanSpace ℝ d) (hv : ρ < ‖v‖) : φ v = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hρ h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  -- Fatou's lemma along the cubes, with the estimate at one mesh size on each cube; the error
  -- term from the zero mode vanishes in the limit because `p > 1`.
  have hεpos : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hε0, .of_forall hε⟩
  have hK : C * ‖𝓕 φ 0‖ₑ + ‖m 0 (𝓕 φ 0)‖ₑ ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top, eNorm_ne_top⟩
  have hlim : Tendsto (fun k ↦ C * eLpNorm φ p volume + ENNReal.ofReal (ε k ^ Fintype.card d) ^
      (1 - 1 / p.toReal) * (C * ‖𝓕 φ 0‖ₑ + ‖m 0 (𝓕 φ 0)‖ₑ)) atTop
      (𝓝 (C * eLpNorm φ p volume)) := by
    simpa using tendsto_const_nhds.add
      (ENNReal.Tendsto.mul_const (tendsto_ofReal_pow_rpow hp1 hp hε0) (.inr hK))
  have hR : ∀ᶠ k in atTop, 2 * ρ ≤ (ε k)⁻¹ :=
    (tendsto_inv_nhdsGT_zero.comp hεpos).eventually_ge_atTop (2 * ρ)
  exact eLpNorm_le_of_tendsto_riemannFourierInv (b := fun ξ ↦ m ξ (𝓕 φ ξ))
    (T := 𝓕⁻ (fun ξ ↦ m ξ (𝓕 φ ξ))) hεpos hb
    (fun y ↦ (tendsto_riemannFourierInv_fourierInv hm hB hψ hr hdecay y).comp hεpos)
    hlim (hR.mono fun k hk ↦ eLpNorm_riemannFourierInv_le hp1.le hp0 (hε k) (hC k) hB
      hφd.continuous hφc (by linarith) hsupp (hsum k))

/-! ### Euclidean multiplier bounds from torus multiplier bounds -/

/-- **Euclidean multipliers from torus multipliers.** Let `1 < p < ∞`, let `m` be strongly
continuous off the origin, and let `εₖ → 0` be positive mesh sizes. If for every `k` the lattice
values `n ↦ m (εₖ n)` satisfy the multiplier bound with constant `C` on the mean-zero
trigonometric polynomials `∑ₙ eₙ ⊗ cₙ` of `Lᵖ(𝕋ᵈ; X)`, then `m` is a Fourier multiplier on
`Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with constant `C`. -/
theorem fourierMultiplierBound_of_eLpNorm_sum_mFourier_smul_le [Nonempty d] (hp1 : 1 < p)
    (hp : p ≠ ∞) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {C : ℝ≥0}
    (hC : ∀ k (s : Finset (d → ℤ)), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (ε k • latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume) :
    FourierMultiplierBound p m C := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hsym := isFourierSymbol_of_continuousOn hm fun ξ hξ ↦
    norm_le_of_eLpNorm_sum_le hp0 hε hε0 hm hC hξ
  exact FourierMultiplierBound.of_eLpNorm_le hp0 hsym fun a ha hap ↦
    eLpNorm_fourierInv_clm_apply_le_of_forall_contDiff_hasCompactSupport hp hsym
      (fun φ hφd hφc ↦ eLpNorm_fourierInv_apply_fourier_le hp1 hp hε hε0 hm hC hφd hφc) ha hap

/-- **The Euclidean multiplier norm is at most the `liminf` of the torus multiplier norms.** Let
`1 < p < ∞`, let `m` be strongly continuous off the origin, and let `εₖ → 0` be positive mesh
sizes. If for every `k` the lattice values `n ↦ m (εₖ n)` satisfy the multiplier bound with
constant `Cₖ` on the mean-zero trigonometric polynomials of `Lᵖ(𝕋ᵈ; X)`, then the Fourier
multiplier norm of `m` on `Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` is at most `liminf Cₖ`. -/
theorem fourierMultiplierNorm_le_liminf_of_eLpNorm_sum_mFourier_smul_le [Nonempty d]
    (hp1 : 1 < p) (hp : p ≠ ∞) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {C : ℕ → ℝ≥0}
    (hC : ∀ k (s : Finset (d → ℤ)), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (ε k • latticePoint n) (c n)) p volume ≤
        C k * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume) :
    fourierMultiplierNorm p m ≤ atTop.liminf fun k ↦ (C k : ℝ≥0∞) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ∞ with rfl | hbt
  · exact le_top
  -- Along a subsequence the constants stay below `b`, and the meshes still tend to `0`.
  obtain ⟨φ, hφm, hφ⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by
    isBoundedDefault) hb)
  have h := fourierMultiplierBound_of_eLpNorm_sum_mFourier_smul_le hp1 hp (fun j ↦ hε (φ j))
    (hε0.comp hφm.tendsto_atTop) hm (C := b.toNNReal) fun j s hs c ↦
      (hC (φ j) s hs c).trans (by
        gcongr
        exact (ENNReal.le_toNNReal_of_coe_le (hφ j).le hbt))
  simpa [ENNReal.coe_toNNReal hbt] using h.norm_le

end TauCeti
