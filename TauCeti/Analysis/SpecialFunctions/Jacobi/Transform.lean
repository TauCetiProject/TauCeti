/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Topology.Order.Compact

/-!
# The Jacobi transform

For real `α`, `β` the **Jacobi transform** of `f : ℝ → ℂ` is

`𝒥f(λ) = ∫₀^∞ f(t) φ_λ(t) Δ(t) dt`,   `Δ(t) = (2 sinh t)^{2α+1} (2 cosh t)^{2β+1}`

(DLMF 15.9.12), with the Jacobi function `φ_λ = φ_λ^{(α,β)}` (`Complex.jacobiFunction`). It is the
spherical transform of the rank-one Riemannian symmetric spaces written in the radius `t`: at
`(α, β) = (n/2 - 1, -1/2)` the weight is `(2 sinh t)^{n-1}`, the radial density of the volume of the
real hyperbolic space of dimension `n` up to a constant, and at `(α, β) = (-1/2, -1/2)` the
transform is the Fourier cosine transform. The inversion and Plancherel formulas of the transform
start from the three properties proved here: holomorphy in `λ`, the Paley–Wiener estimate and the
symmetry of the Jacobi operator `L` for the measure `Δ(t) dt`.

The weight is at most a multiple of `t^{2α+1}` near `0` (`TauCeti.exists_jacobiWeight_le_rpow`),
so it is integrable near `0` when `α > -1`, and its logarithmic derivative is the first-order
coefficient `(2α + 1) coth t + (2β + 1) tanh t` of `L` (`TauCeti.hasDerivAt_jacobiWeight`), which is
the identity `(Δ u')' = Δ L u`. It gives Green's identity
`(Δ (f' g - f g'))' = Δ (L f · g - f · L g)`, and so the symmetry
`∫₀^∞ (L f) g Δ dt = ∫₀^∞ f (L g) Δ dt`: the boundary term vanishes at `0` because
`f'(0) = g'(0) = 0` and `t Δ(t) = O(t^{2α+2})`, and at `∞` because `f` has compact support. Taking
`g = φ_λ` gives `𝒥(L f)(λ) = -(λ² + ρ²) 𝒥f(λ)`.

## Main definitions

* `TauCeti.jacobiWeight α β t`: the weight `Δ(t) = (2 sinh t)^{2α+1} (2 cosh t)^{2β+1}`.
* `TauCeti.jacobiTransform α β f λ`: the Jacobi transform `𝒥f(λ)`.

## Main results

* `TauCeti.integrableOn_jacobiWeight`: for `α > -1` the weight is integrable on `(0, R]`.
* `TauCeti.jacobiTransform_neg`: `𝒥f(-λ) = 𝒥f(λ)`.
* `TauCeti.jacobiTransform_smul`, `TauCeti.jacobiTransform_add`, `TauCeti.jacobiTransform_sub`:
  `f ↦ 𝒥f(λ)` is linear (additivity for integrable integrands).
* `TauCeti.differentiable_jacobiTransform`: for `α > -1` and `f` continuous with compact support,
  `𝒥f` is entire.
* `TauCeti.exists_norm_jacobiTransform_le`: the Paley–Wiener estimate `|𝒥f(λ)| ≤ C e^{R |Im λ|}`
  for `f` continuous with support in `[-R, R]`, when `α ≥ -1/2` and `α + β + 1 ≥ 0` (in particular
  when `α ≥ β ≥ -1/2`), from the exponential bound `|φ_λ(t)| ≤ e^{|Im λ| |t|}`.
* `TauCeti.hasDerivAt_jacobiWeight_mul_wronskian`: Green's identity
  `(Δ (f' g - f g'))' = Δ (L f · g - f · L g)` on `t > 0`, for `C²` functions `f`, `g`.
* `TauCeti.integral_jacobiOperator_mul_eq_integral_mul_jacobiOperator`: the symmetry of `L` for
  `Δ(t) dt`, `∫₀^∞ (L f) g Δ dt = ∫₀^∞ f (L g) Δ dt` for `α > -1`, `f` a compactly supported `C²`
  function and `g` a `C²` function with `f'(0) = g'(0) = 0`.
* `TauCeti.jacobiTransform_jacobiOperator`: for `α > -1` and `f` a compactly supported `C²`
  function with `f'(0) = 0`, `𝒥(L f)(λ) = -(λ² + ρ²) 𝒥f(λ)` with `ρ = α + β + 1`.

## References

* NIST Digital Library of Mathematical Functions, 15.9.12.
* T. H. Koornwinder, *Jacobi functions and analysis on noncompact semisimple Lie groups*, in
  *Special Functions: Group Theoretical Aspects and Applications*, Reidel, 1984, §2.
* A. U. Klimyk and N. Ya. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia Math. Sci. 59,
  Springer, 1995, Part II, Ch. 5, §2.4, (13).
* G. Heckman and H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric
  Spaces*, Academic Press, 1994, Part I, §5.4, (5.4.2).
* lean-SFVK (B. J. Braams, <https://github.com/bjbraams/lean-SFVK>), file
  `SFVK/RankOne/JacobiTransform.lean`, a prior formalization of `jacobiTransform_neg`,
  `differentiable_jacobiTransform` and `jacobiTransform_jacobiOperator` under the same names, and
  of the Paley–Wiener estimate `TauCeti.exists_norm_jacobiTransform_le` under the name
  `norm_jacobiTransform_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace TauCeti

/-- The weight `Δ(t) = (2 sinh t)^{2α+1} (2 cosh t)^{2β+1}` of the Jacobi transform
(DLMF 15.9.12), used on `t > 0`. -/
def jacobiWeight (α β t : ℝ) : ℝ :=
  (2 * Real.sinh t) ^ (2 * α + 1) * (2 * Real.cosh t) ^ (2 * β + 1)

/-- The defining formula of `TauCeti.jacobiWeight`. -/
theorem jacobiWeight_def (α β t : ℝ) :
    jacobiWeight α β t = (2 * Real.sinh t) ^ (2 * α + 1) * (2 * Real.cosh t) ^ (2 * β + 1) :=
  (rfl)

/-- The Jacobi weight is positive on `t > 0`. -/
theorem jacobiWeight_pos (α β : ℝ) {t : ℝ} (ht : 0 < t) : 0 < jacobiWeight α β t := by
  have hs : 0 < 2 * Real.sinh t := by positivity [Real.sinh_pos_iff.mpr ht]
  rw [jacobiWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos (by positivity) _)

/-- The Jacobi weight is measurable. -/
@[fun_prop]
theorem measurable_jacobiWeight (α β : ℝ) : Measurable (jacobiWeight α β) := by
  unfold jacobiWeight
  fun_prop

/-- The Jacobi weight is continuous on `t > 0`. -/
theorem continuousOn_jacobiWeight (α β : ℝ) : ContinuousOn (jacobiWeight α β) (Ioi 0) := by
  intro t ht
  have hs : 2 * Real.sinh t ≠ 0 := by positivity [Real.sinh_pos_iff.mpr (mem_Ioi.mp ht)]
  have hc : 2 * Real.cosh t ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  unfold jacobiWeight
  exact ((Real.continuous_sinh.const_mul 2).continuousAt.rpow_const (.inl hs)).mul
    ((Real.continuous_cosh.const_mul 2).continuousAt.rpow_const (.inl hc))

/-- The logarithmic derivative of the Jacobi weight is the first-order coefficient
`(2α + 1) coth t + (2β + 1) tanh t` of the Jacobi operator: `Δ' = Δ · ((2α + 1) coth t +
(2β + 1) tanh t)` on `t > 0`. Equivalently `(Δ u')' = Δ L u`, the symmetry of the Jacobi operator
for the measure `Δ(t) dt`. -/
theorem hasDerivAt_jacobiWeight (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (jacobiWeight α β)
      (((2 * α + 1) * Real.coth t + (2 * β + 1) * Real.tanh t) * jacobiWeight α β t) t := by
  have h1 := ((Real.hasDerivAt_sinh t).const_mul 2).rpow_const (p := 2 * α + 1)
    (.inl (by positivity))
  have h2 := ((Real.hasDerivAt_cosh t).const_mul 2).rpow_const (p := 2 * β + 1)
    (.inl (by positivity))
  convert h1.mul h2 using 1
  · exact funext (jacobiWeight_def α β)
  rw [jacobiWeight_def, Real.rpow_sub_one (by positivity), Real.rpow_sub_one (by positivity),
    Real.coth_eq_cosh_div_sinh, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- Near the origin the Jacobi weight is at most a multiple of `t^{2α+1}`: on every interval
`(0, R]` one has `Δ(t) ≤ C t^{2α+1}`. -/
theorem exists_jacobiWeight_le_rpow (α β R : ℝ) :
    ∃ C, ∀ t ∈ Ioc 0 R, jacobiWeight α β t ≤ C * t ^ (2 * α + 1) := by
  -- The factor `(2 cosh t)^{2β+1}` is continuous, hence bounded on `[0, R]`.
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    (f := fun t => (2 * Real.cosh t) ^ (2 * β + 1))
    ((Real.continuous_cosh.const_mul 2).rpow_const fun t => .inl (by positivity)).continuousOn
  -- On `(0, R]`, `t ≤ sinh t ≤ e^{R²/6} t`.
  set K := 2 * Real.exp (R ^ 2 / 6)
  refine ⟨B * max (2 ^ (2 * α + 1)) (K ^ (2 * α + 1)), fun t ht => ?_⟩
  have ht0 := ht.1
  have hs : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht0.le
  have hs' : Real.sinh t ≤ t * Real.exp (R ^ 2 / 6) := by
    refine (_root_.Real.sinh_le_mul_exp_sq_div_six ht0.le).trans ?_
    gcongr
    exact ht.2
  have hcos : (2 * Real.cosh t) ^ (2 * β + 1) ≤ B := by
    have := hB t ⟨ht0.le, ht.2⟩
    rwa [Real.norm_of_nonneg (by positivity)] at this
  have hsin : (2 * Real.sinh t) ^ (2 * α + 1) ≤
      max (2 ^ (2 * α + 1)) (K ^ (2 * α + 1)) * t ^ (2 * α + 1) := by
    rcases le_total 0 (2 * α + 1) with hp | hp
    · calc (2 * Real.sinh t) ^ (2 * α + 1) ≤ (K * t) ^ (2 * α + 1) :=
            Real.rpow_le_rpow (by linarith) (by simp only [K]; linarith) hp
        _ = K ^ (2 * α + 1) * t ^ (2 * α + 1) := Real.mul_rpow (by positivity) ht0.le
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · calc (2 * Real.sinh t) ^ (2 * α + 1) ≤ (2 * t) ^ (2 * α + 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp
        _ = 2 ^ (2 * α + 1) * t ^ (2 * α + 1) := Real.mul_rpow (by positivity) ht0.le
        _ ≤ _ := by gcongr; exact le_max_left _ _
  rw [jacobiWeight_def]
  calc (2 * Real.sinh t) ^ (2 * α + 1) * (2 * Real.cosh t) ^ (2 * β + 1)
      ≤ max (2 ^ (2 * α + 1)) (K ^ (2 * α + 1)) * t ^ (2 * α + 1) * B := by
        gcongr
    _ = _ := by ring

/-- For `α > -1` the Jacobi weight is integrable on every interval `(0, R]`. -/
theorem integrableOn_jacobiWeight {α : ℝ} (hα : -1 < α) (β R : ℝ) :
    IntegrableOn (jacobiWeight α β) (Ioc 0 R) := by
  obtain ⟨C, hC⟩ := exists_jacobiWeight_le_rpow α β R
  rcases le_or_gt 0 R with hR | hR
  · have hp : IntegrableOn (fun t : ℝ => C * t ^ (2 * α + 1)) (Ioc 0 R) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C
    refine hp.mono' (measurable_jacobiWeight α β).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_of_nonneg (jacobiWeight_pos α β ht.1).le]
    exact hC t ht
  · rw [Ioc_eq_empty_of_le hR.le]
    exact integrableOn_empty

/-- The Jacobi weight of the real hyperbolic space of dimension `n`, at `(α, β) = (n/2 - 1, -1/2)`,
is `(2 sinh t)^{n-1}`. -/
theorem jacobiWeight_natCast_div_two_sub_one_neg_one_div_two {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    jacobiWeight ((n : ℝ) / 2 - 1) (-1 / 2) t = (2 * Real.sinh t) ^ (n - 1) := by
  have h : 2 * ((n : ℝ) / 2 - 1) + 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
    ring
  rw [jacobiWeight_def, h, Real.rpow_natCast]
  norm_num

/-- At `(α, β) = (-1/2, -1/2)` the Jacobi weight is `1`, and the Jacobi transform is the Fourier
cosine transform. -/
@[simp]
theorem jacobiWeight_neg_one_div_two_neg_one_div_two (t : ℝ) :
    jacobiWeight (-1 / 2) (-1 / 2) t = 1 := by
  norm_num [jacobiWeight_def]

/-- For `α > -1`, a function that is bounded on `(0, R]` and vanishes beyond `R` is integrable on
`(0, ∞)` against the Jacobi weight. -/
theorem integrableOn_mul_jacobiWeight {α : ℝ} (hα : -1 < α) (β : ℝ) {g : ℝ → ℂ} {B R : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) (hB : ∀ t ∈ Ioc 0 R, ‖g t‖ ≤ B)
    (hR : ∀ t, R < t → g t = 0) :
    IntegrableOn (fun t => g t * jacobiWeight α β t) (Ioi 0) := by
  have hint : IntegrableOn (fun t => g t * jacobiWeight α β t) (Ioc 0 R) :=
    (integrableOn_jacobiWeight hα β R).ofReal.bdd_mul
      (hg.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hB))
  refine hint.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have hRt : R < t := not_le.mp fun h => ht.2 ⟨ht.1, h⟩
  simp [hR t hRt]

/-- The **Jacobi transform** `𝒥f(λ) = ∫₀^∞ f(t) φ_λ(t) Δ(t) dt` of `f : ℝ → ℂ`, with the Jacobi
function `φ_λ = φ_λ^{(α,β)}` and the Jacobi weight `Δ(t) = (2 sinh t)^{2α+1} (2 cosh t)^{2β+1}`
(DLMF 15.9.12). It is the Bochner integral, so its value is `0` when the integrand is not
integrable. -/
def jacobiTransform (α β : ℝ) (f : ℝ → ℂ) (lam : ℂ) : ℂ :=
  ∫ t in Ioi 0, f t * jacobiFunction α β lam t * jacobiWeight α β t

/-- The defining formula of `TauCeti.jacobiTransform`. -/
theorem jacobiTransform_def (α β : ℝ) (f : ℝ → ℂ) (lam : ℂ) :
    jacobiTransform α β f lam = ∫ t in Ioi 0, f t * jacobiFunction α β lam t * jacobiWeight α β t :=
  (rfl)

/-- The Jacobi transform is even in the spectral parameter: `𝒥f(-λ) = 𝒥f(λ)`. -/
@[simp]
theorem jacobiTransform_neg (α β : ℝ) (f : ℝ → ℂ) (lam : ℂ) :
    jacobiTransform α β f (-lam) = jacobiTransform α β f lam := by
  simp only [jacobiTransform_def, jacobiFunction_neg_spectral]

/-- The Jacobi transform of `0` is `0`. -/
@[simp]
theorem jacobiTransform_zero (α β : ℝ) (lam : ℂ) : jacobiTransform α β 0 lam = 0 := by
  simp [jacobiTransform_def]

/-- The Jacobi transform commutes with scalar multiplication: `𝒥(c f)(λ) = c 𝒥f(λ)`. -/
@[simp]
theorem jacobiTransform_smul (α β : ℝ) (c : ℂ) (f : ℝ → ℂ) (lam : ℂ) :
    jacobiTransform α β (c • f) lam = c • jacobiTransform α β f lam := by
  simp only [jacobiTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- The Jacobi transform is additive on functions whose transform integrands are integrable. -/
theorem jacobiTransform_add (α β : ℝ) {f g : ℝ → ℂ} {lam : ℂ}
    (hf : IntegrableOn (fun t => f t * jacobiFunction α β lam t * jacobiWeight α β t) (Ioi 0))
    (hg : IntegrableOn (fun t => g t * jacobiFunction α β lam t * jacobiWeight α β t) (Ioi 0)) :
    jacobiTransform α β (f + g) lam = jacobiTransform α β f lam + jacobiTransform α β g lam := by
  simp only [jacobiTransform_def, Pi.add_apply, add_mul]
  exact integral_add hf hg

/-- The Jacobi transform is subtractive on functions whose transform integrands are integrable. -/
theorem jacobiTransform_sub (α β : ℝ) {f g : ℝ → ℂ} {lam : ℂ}
    (hf : IntegrableOn (fun t => f t * jacobiFunction α β lam t * jacobiWeight α β t) (Ioi 0))
    (hg : IntegrableOn (fun t => g t * jacobiFunction α β lam t * jacobiWeight α β t) (Ioi 0)) :
    jacobiTransform α β (f - g) lam = jacobiTransform α β f lam - jacobiTransform α β g lam := by
  simp only [jacobiTransform_def, Pi.sub_apply, sub_mul]
  exact integral_sub hf hg

/-- For `α > -1`, the integrand `f φ_λ Δ` of the Jacobi transform of a continuous compactly
supported `f` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_jacobiFunction_mul_jacobiWeight {α : ℝ} (hα : -1 < α) (β : ℝ)
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) (lam : ℂ) :
    IntegrableOn (fun t => f t * jacobiFunction α β lam t * jacobiWeight α β t) (Ioi 0) := by
  obtain ⟨R, hR⟩ := hfs.eventuallyEq_zero_atTop.exists_forall_of_atTop
  have hg : Continuous fun t => f t * jacobiFunction α β lam t :=
    hf.mul ((continuous_jacobiFunction (α : ℂ) β).comp (continuous_const.prodMk continuous_id))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn hg.continuousOn
  exact integrableOn_mul_jacobiWeight hα β hg.aestronglyMeasurable
    (fun t ht => hB t (Ioc_subset_Icc_self ht)) fun t ht => by simp [hR t ht.le]

/-- **Holomorphy of the Jacobi transform**: for `α > -1` and `f` continuous with compact support,
`λ ↦ 𝒥f(λ)` is entire. -/
theorem differentiable_jacobiTransform {α : ℝ} (hα : -1 < α) (β : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    Differentiable ℂ (jacobiTransform α β f) := by
  obtain ⟨R, hR⟩ := hfs.eventuallyEq_zero_atTop.exists_forall_of_atTop
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hfs
  have hφ := continuous_jacobiFunction (α : ℂ) β
  have hfw : IntegrableOn (fun t => f t * jacobiWeight α β t) (Ioi 0) :=
    integrableOn_mul_jacobiWeight hα β hf.aestronglyMeasurable (fun t _ => hA t)
      fun t ht => hR t ht.le
  rw [← differentiableOn_univ, funext (jacobiTransform_def α β f)]
  refine (analyticOnNhd_integral_of_dominated isOpen_univ (fun lam _ => ?_) (fun x _ => ?_)
    (ae_of_all _ fun t => (((differentiable_jacobiFunction (α : ℂ) β t).const_mul (f t)).mul_const
      _).differentiableOn)).differentiableOn
  · exact (hf.mul (hφ.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp (measurable_jacobiWeight α β)).aestronglyMeasurable
  -- On `closedBall x 1 × [0, R]` the Jacobi function is bounded by compactness.
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := 0) (b := R))).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    fun t => M * ‖f t * (jacobiWeight α β t : ℂ)‖, hfw.norm.const_mul M,
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht y hy => ?_)⟩
  by_cases hft : f t = 0
  · simp [hft]
  have htR : t ≤ R := not_lt.mp fun h => hft (hR t h.le)
  rw [mul_right_comm, norm_mul (f t * (jacobiWeight α β t : ℂ)) (jacobiFunction (α : ℂ) β y t),
    mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hM (y, t) ⟨Metric.ball_subset_closedBall hy, (mem_Ioi.mp ht).le, htR⟩) (norm_nonneg _)

/-- **The Paley–Wiener estimate** for the Jacobi transform: for real `α ≥ -1/2` and real `β` with
`α + β + 1 ≥ 0` (in particular for `α ≥ β ≥ -1/2`), and `f` continuous with support in
`[-R, R]`, `|𝒥f(λ)| ≤ C e^{R |Im λ|}` for every complex `λ`. -/
theorem exists_norm_jacobiTransform_le {α β : ℝ} (hα : -1 / 2 ≤ α) (hρ : 0 ≤ α + β + 1)
    {f : ℝ → ℂ} (hf : Continuous f) {R : ℝ} (hR : tsupport f ⊆ Icc (-R) R) :
    ∃ C, ∀ lam : ℂ, ‖jacobiTransform α β f lam‖ ≤ C * Real.exp (R * |lam.im|) := by
  have hfs : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hR
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hfs
  have hfw : IntegrableOn (fun t => f t * jacobiWeight α β t) (Ioi 0) :=
    integrableOn_mul_jacobiWeight (B := A) (R := R) (by linarith) β hf.aestronglyMeasurable
      (fun t _ => hA t) fun t ht => image_eq_zero_of_notMem_tsupport fun h => by
        linarith [(hR h).2]
  refine ⟨∫ t in Ioi 0, ‖f t * (jacobiWeight α β t : ℂ)‖, fun lam => ?_⟩
  rw [jacobiTransform_def, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hfw.norm.mul_const _)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  by_cases hft : f t = 0
  · simp [hft]
  have htR : t ≤ R := (hR (subset_tsupport f hft)).2
  calc ‖f t * jacobiFunction α β lam t * (jacobiWeight α β t : ℂ)‖
      = ‖jacobiFunction (α : ℂ) β lam t‖ * ‖f t * (jacobiWeight α β t : ℂ)‖ := by
        rw [mul_right_comm, norm_mul, mul_comm]
    _ ≤ Real.exp (R * |lam.im|) * ‖f t * (jacobiWeight α β t : ℂ)‖ := by
        refine mul_le_mul_of_nonneg_right ((norm_jacobiFunction_le_exp hα hρ lam t).trans ?_)
          (norm_nonneg _)
        rw [abs_of_pos (mem_Ioi.mp ht), mul_comm R]
        gcongr
    _ = _ := mul_comm _ _

/-- The Jacobi operator applied to any function is measurable. -/
private theorem measurable_jacobiOperator (α β : ℝ) (u : ℝ → ℂ) :
    Measurable (jacobiOperator α β u) := by
  simp only [funext (jacobiOperator_ofReal α β u), funext Real.coth_eq_cosh_div_sinh]
  exact (measurable_deriv _).add (by fun_prop)

/-- On `0 < t ≤ R`, the first-order coefficient of the Jacobi operator times a quantity
`0 ≤ x ≤ min (M t) M₁` is bounded independently of `t`: the pole `coth t ~ 1/t` is cancelled by
`x ≤ M t`. -/
private theorem abs_jacobiCoeff_mul_le {α β t R x M M₁ : ℝ} (ht : t ∈ Ioc 0 R) (hx : 0 ≤ x)
    (hxM : x ≤ M * t) (hx₁ : x ≤ M₁) :
    |(2 * α + 1) * Real.coth t + (2 * β + 1) * Real.tanh t| * x ≤
      |2 * α + 1| * (M * Real.cosh R) + |2 * β + 1| * M₁ := by
  have ht0 := ht.1
  have hs := Real.sinh_pos_iff.mpr ht0
  have hcoth : 0 ≤ Real.coth t := by
    rw [Real.coth_eq_cosh_div_sinh]
    exact div_nonneg (Real.cosh_pos t).le hs.le
  have htanh : 0 ≤ Real.tanh t := Real.tanh_nonneg_iff.mpr ht0.le
  -- `coth t · x ≤ (cosh t / t) · M t ≤ M cosh R`, using `t ≤ sinh t`.
  have hcf : Real.coth t * x ≤ M * Real.cosh R := by
    have h1 : Real.coth t * t ≤ Real.cosh t := by
      rw [Real.coth_eq_cosh_div_sinh, div_mul_eq_mul_div, div_le_iff₀ hs]
      exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr ht0.le) (Real.cosh_pos t).le
    have h2 : Real.cosh t ≤ Real.cosh R := Real.cosh_le_cosh.mpr (by
      rw [abs_of_pos ht0, abs_of_pos (ht0.trans_le ht.2)]
      exact ht.2)
    have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left (hx.trans hxM) ht0
    calc Real.coth t * x ≤ Real.coth t * (M * t) := mul_le_mul_of_nonneg_left hxM hcoth
      _ = M * (Real.coth t * t) := by ring
      _ ≤ M * Real.cosh R := mul_le_mul_of_nonneg_left (h1.trans h2) hM0
  calc |(2 * α + 1) * Real.coth t + (2 * β + 1) * Real.tanh t| * x
      ≤ (|2 * α + 1| * Real.coth t + |2 * β + 1| * Real.tanh t) * x := by
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hx
        rw [abs_mul, abs_mul, abs_of_nonneg hcoth, abs_of_nonneg htanh]
    _ = |2 * α + 1| * (Real.coth t * x) + |2 * β + 1| * (Real.tanh t * x) := by ring
    _ ≤ |2 * α + 1| * (M * Real.cosh R) + |2 * β + 1| * M₁ := by
        gcongr
        exact (mul_le_of_le_one_left hx (Real.tanh_lt_one t).le).trans hx₁

/-- For a `C²` function `f` with `f'(0) = 0`, the function `L f` is bounded on every interval
`(0, R]`. -/
private theorem exists_norm_jacobiOperator_le (α β : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hf0 : deriv f 0 = 0) (R : ℝ) :
    ∃ B, ∀ t ∈ Ioc 0 R, ‖jacobiOperator α β f t‖ ≤ B := by
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    (hf1.continuous_deriv le_rfl).continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    (hf.continuous_deriv one_le_two).continuousOn
  obtain ⟨M, hM⟩ := hf.exists_norm_deriv_le_mul hf0 R
  refine ⟨M₂ + (|2 * α + 1| * (M * Real.cosh R) + |2 * β + 1| * M₁), fun t ht => ?_⟩
  have ht' := Ioc_subset_Icc_self ht
  rw [jacobiOperator_ofReal]
  refine (norm_add_le _ _).trans (add_le_add (hM₂ t ht') ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_jacobiCoeff_mul_le ht (norm_nonneg _) (hM t ht') (hM₁ t ht')

/-- For `α > -1`, a compactly supported `C²` function `f` with `f'(0) = 0` and a continuous `g`,
the function `(L f) g Δ` is integrable on `(0, ∞)`. With `g = φ_λ` this is the integrand of the
Jacobi transform of `L f`. -/
theorem integrableOn_jacobiOperator_mul_mul_jacobiWeight {α : ℝ} (hα : -1 < α) (β : ℝ)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) (hf0 : deriv f 0 = 0)
    (hg : Continuous g) :
    IntegrableOn (fun t => jacobiOperator α β f t * g t * jacobiWeight α β t) (Ioi 0) := by
  -- `f'` and `f''` vanish to the right of some `R`.
  obtain ⟨R, hR⟩ := (hfs.deriv.eventuallyEq_zero_atTop.and
    hfs.deriv.deriv.eventuallyEq_zero_atTop).exists_forall_of_atTop
  obtain ⟨B, hB⟩ := exists_norm_jacobiOperator_le α β hf hf0 R
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn hg.continuousOn
  refine integrableOn_mul_jacobiWeight hα β
    ((measurable_jacobiOperator α β f).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (B := B * N) (R := R) (fun t ht => ?_) fun t ht => ?_
  · rw [norm_mul]
    exact mul_le_mul (hB t ht) (hN t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
      ((norm_nonneg _).trans (hB t ht))
  · simp [jacobiOperator_ofReal, (hR t ht.le).1, (hR t ht.le).2]

/-- For `α > -1`, a continuous compactly supported `f` and a `C²` function `g` with `g'(0) = 0`, the
function `f (L g) Δ` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_jacobiOperator_mul_jacobiWeight {α : ℝ} (hα : -1 < α) (β : ℝ)
    {f g : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) (hg : ContDiff ℝ 2 g)
    (hg0 : deriv g 0 = 0) :
    IntegrableOn (fun t => f t * jacobiOperator α β g t * jacobiWeight α β t) (Ioi 0) := by
  obtain ⟨R, hR⟩ := hfs.eventuallyEq_zero_atTop.exists_forall_of_atTop
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hfs
  obtain ⟨B, hB⟩ := exists_norm_jacobiOperator_le α β hg hg0 R
  refine integrableOn_mul_jacobiWeight hα β
    (hf.aestronglyMeasurable.mul (measurable_jacobiOperator α β g).aestronglyMeasurable)
    (B := A * B) (R := R) (fun t ht => ?_) fun t ht => by simp [hR t ht.le]
  rw [norm_mul]
  exact mul_le_mul (hA t) (hB t ht) (norm_nonneg _) ((norm_nonneg _).trans (hA t))

/-- **Green's identity for the Jacobi operator**: for `C²` functions `f` and `g`, the boundary term
`Δ (f' g - f g')` has derivative `Δ (L f · g - f · L g)` on `t > 0`. -/
theorem hasDerivAt_jacobiWeight_mul_wronskian (α β : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (jacobiWeight α β s : ℂ) * (deriv f s * g s - f s * deriv g s))
      (jacobiOperator α β f t * g t * jacobiWeight α β t -
        f t * jacobiOperator α β g t * jacobiWeight α β t) t := by
  have hd (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) : HasDerivAt u (deriv u t) t :=
    ((hu.differentiable one_ne_zero) t).hasDerivAt
  refine ((hasDerivAt_jacobiWeight α β ht).ofReal_comp.mul
    (((hd _ (contDiff_succ_iff_deriv.mp hf).2.2).mul (hd _ hg.of_succ)).sub
      ((hd _ hf.of_succ).mul (hd _ (contDiff_succ_iff_deriv.mp hg).2.2)))) |>.congr_deriv ?_
  rw [jacobiOperator_ofReal, jacobiOperator_ofReal, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply]
  push_cast
  ring

/-- If `|u(t)| ≤ K t` on `(0, 1]` and `α > -1`, then `Δ(t) u(t) → 0` as `t → 0⁺`. -/
private theorem tendsto_jacobiWeight_mul_nhdsGT_zero {α : ℝ} (hα : -1 < α) (β : ℝ) {u : ℝ → ℂ}
    {K : ℝ} (hu : ∀ t ∈ Ioc 0 1, ‖u t‖ ≤ K * t) :
    Tendsto (fun t => (jacobiWeight α β t : ℂ) * u t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_jacobiWeight_le_rpow α β 1
  have hp : 2 * α + 1 + 1 ≠ 0 := by linarith
  have hlim : Tendsto (fun t : ℝ => C * K * t ^ (2 * α + 1 + 1)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => C * K * t ^ (2 * α + 1 + 1)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (.inr (by linarith)))
    have h' := h.tendsto
    rw [Real.zero_rpow hp, mul_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hw := jacobiWeight_pos α β ht.1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le, Real.rpow_add_one ht.1.ne']
  calc jacobiWeight α β t * ‖u t‖ ≤ C * t ^ (2 * α + 1) * (K * t) :=
        mul_le_mul (hC t ht) (hu t ht) (norm_nonneg _) (hw.le.trans (hC t ht))
    _ = C * K * (t ^ (2 * α + 1) * t) := by ring

/-- For `α > -1` and `C²` functions `f`, `g` with `f'(0) = g'(0) = 0`, the boundary term
`Δ (f' g - f g')` tends to `0` at `0⁺`: both `f'` and `g'` vanish at `0`, so the bracket is
`O(t)`, and `t Δ(t) = O(t^{2α+2})`. -/
private theorem tendsto_jacobiWeight_mul_wronskian_nhdsGT_zero {α : ℝ} (hα : -1 < α) (β : ℝ)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hf0 : deriv f 0 = 0) (hg : ContDiff ℝ 2 g)
    (hg0 : deriv g 0 = 0) :
    Tendsto (fun s => (jacobiWeight α β s : ℂ) * (deriv f s * g s - f s * deriv g s)) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨Mf, hMf⟩ := hf.exists_norm_deriv_le_mul hf0 1
  obtain ⟨Mg, hMg⟩ := hg.exists_norm_deriv_le_mul hg0 1
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine tendsto_jacobiWeight_mul_nhdsGT_zero hα β (K := Mf * N + F * Mg) fun t ht => ?_
  have ht' := Ioc_subset_Icc_self ht
  calc ‖deriv f t * g t - f t * deriv g t‖ ≤ ‖deriv f t‖ * ‖g t‖ + ‖f t‖ * ‖deriv g t‖ := by
        rw [← norm_mul, ← norm_mul]
        exact norm_sub_le _ _
    _ ≤ Mf * t * N + F * (Mg * t) :=
        add_le_add (mul_le_mul (hMf t ht') (hN t ht') (norm_nonneg _)
          ((norm_nonneg _).trans (hMf t ht')))
          (mul_le_mul (hF t ht') (hMg t ht') (norm_nonneg _) ((norm_nonneg _).trans (hF t ht')))
    _ = (Mf * N + F * Mg) * t := by ring

/-- **The Jacobi operator is symmetric** for the measure `Δ(t) dt`: for `α > -1`, a compactly
supported `C²` function `f` and a `C²` function `g` with `f'(0) = g'(0) = 0`,
`∫₀^∞ (L f) g Δ dt = ∫₀^∞ f (L g) Δ dt`. -/
theorem integral_jacobiOperator_mul_eq_integral_mul_jacobiOperator {α : ℝ} (hα : -1 < α) (β : ℝ)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) (hf0 : deriv f 0 = 0)
    (hg : ContDiff ℝ 2 g) (hg0 : deriv g 0 = 0) :
    ∫ t in Ioi 0, jacobiOperator α β f t * g t * jacobiWeight α β t =
      ∫ t in Ioi 0, f t * jacobiOperator α β g t * jacobiWeight α β t := by
  -- Integrate the derivative of the boundary term `W = Δ (f' g - f g')` over `(0, ∞)`;
  -- `W` vanishes at `0` and eventually at `∞`, as `f` and `f'` have compact support.
  set W : ℝ → ℂ := fun s => (jacobiWeight α β s : ℂ) * (deriv f s * g s - f s * deriv g s)
  have hint₁ := integrableOn_jacobiOperator_mul_mul_jacobiWeight hα β hf hfs hf0 hg.continuous
  have hint₂ := integrableOn_mul_jacobiOperator_mul_jacobiWeight hα β hf.continuous hfs hg hg0
  have hW0 : W 0 = 0 := by
    simp [W, hf0, hg0]
  have hWc : ContinuousWithinAt W (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hW0]
    exact tendsto_jacobiWeight_mul_wronskian_nhdsGT_zero hα β hf hf0 hg hg0
  have hWtop : Tendsto W atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfs.eventuallyEq_zero_atTop, hfs.deriv.eventuallyEq_zero_atTop] with t h₀ h₁
    simp [W, h₀, h₁]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hWc
    (fun t ht => hasDerivAt_jacobiWeight_mul_wronskian α β hf hg ht) (hint₁.sub hint₂) hWtop
  rw [integral_sub hint₁ hint₂, hW0, sub_zero] at h
  exact sub_eq_zero.mp h

/-- **The Jacobi transform diagonalizes the Jacobi operator**: for `α > -1` and a compactly
supported `C²` function `f` with `f'(0) = 0` (for instance a smooth even compactly supported
function), `𝒥(L f)(λ) = -(λ² + ρ²) 𝒥f(λ)` with `ρ = α + β + 1`. -/
theorem jacobiTransform_jacobiOperator {α : ℝ} (hα : -1 < α) (β : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) (hf0 : deriv f 0 = 0) (lam : ℂ) :
    jacobiTransform α β (jacobiOperator α β f) lam =
      -(lam ^ 2 + (α + β + 1) ^ 2) * jacobiTransform α β f lam := by
  rw [jacobiTransform_def, jacobiTransform_def,
    integral_jacobiOperator_mul_eq_integral_mul_jacobiOperator hα β hf hfs hf0
      (contDiff_jacobiFunction _ _ _) (deriv_jacobiFunction_zero _ _ _), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [jacobiOperator_jacobiFunction _ _ _ (mem_Ioi.mp ht).ne']
  ring

end TauCeti
