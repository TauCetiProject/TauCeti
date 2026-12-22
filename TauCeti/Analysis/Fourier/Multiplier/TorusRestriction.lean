/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Torus.Projection
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import all TauCeti.Analysis.Fourier.Multiplier.TrigonometricSum
import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.Averaging.Continuous
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Covering.Affine
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Analysis.Fourier.FinsetSum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Restricting Euclidean Fourier multipliers to the torus

Let `m : ℝᵈ → 𝓛(X, Y)` satisfy a Fourier multiplier bound with constant `C` on Bochner `Lᵖ`,
`1 ≤ p < ∞`. At lattice points `k ∈ ℤᵈ` that are Lebesgue points of the tested orbits
`ξ ↦ m ξ x`, the values `m k` act on trigonometric polynomials on the torus `𝕋ᵈ` with the same
constant:

`‖∑ₖ eₖ ⊗ m k xₖ‖_{Lᵖ(𝕋ᵈ; Y)} ≤ C ‖∑ₖ eₖ ⊗ xₖ‖_{Lᵖ(𝕋ᵈ; X)}`

(`TauCeti.FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le`). The symbol
need not be continuous, each lattice point need only be a Lebesgue point for the vector tested
there, and no reflexivity, separability or UMD property of the fibres is assumed. This is the
restriction half of the transference between Euclidean and periodic multipliers.

The same bound holds on any invertible affine image of the integer lattice, written in
period coordinates. In particular choosing the frequency map to be the inverse transpose
of a period basis gives restriction to the dual lattice, without a covolume factor.
The Lebesgue-point hypotheses are imposed in the original Euclidean coordinates; they
are transported through the linear map rather than replaced by continuity assumptions.

Randomized estimates restrict in the same way. If finitely many symbols `m j` satisfy
`‖∑ⱼ rⱼ ⊗ 𝓕⁻ (m j a)‖_{Lᵖ(ℝᵈ × Ω; Y)} ≤ C ‖𝓕⁻ a‖_{Lᵖ(ℝᵈ; X)}` for random coefficients
`rⱼ ∈ Lᵖ(P)` (independent phases, signs or Gaussian variables), then at common Lebesgue points
the lattice values satisfy
`‖∑ⱼ rⱼ ⊗ ∑ₖ eₖ ⊗ m j k (c k)‖_{Lᵖ(𝕋ᵈ × Ω; Y)} ≤ C ‖∑ₖ eₖ ⊗ c k‖_{Lᵖ(𝕋ᵈ; X)}`
(`TauCeti.eLpNorm_randomized_sum_mFourier_smul_symbol_latticePoint_le`, and its affine form
`TauCeti.eLpNorm_randomized_sum_mFourier_smul_symbol_affine_latticePoint_le`). For frequency
projections onto measurable sets this holds as soon as no sampled frequency lies on the frontier
of a set (`TauCeti.eLpNorm_randomized_sum_mFourier_smul_indicator_affine_latticePoint_le`), which
transfers Littlewood–Paley upper estimates from `ℝᵈ` to the torus. The randomized estimate is a
multiplier bound for the symbol `ξ ↦ ∑ⱼ rⱼ ⊗ m j ξ` with values in `𝓛(X, Lᵖ(P; Y))`, since the
`Lᵖ(ℝᵈ; Lᵖ(P; Y))` and `Lᵖ(ℝᵈ × Ω; Y)` norms agree.

The windowed packet estimates are shared with the transference to trigonometric sums with
arbitrary frequencies in `TauCeti.Analysis.Fourier.Multiplier.TrigonometricSum`.

## Implementation notes

The multiplier is tested on the windowed polynomials `x ↦ φ x • P (R • x)`, where `φ` is a
compactly supported smooth window and `R → ∞`. Dilating the symbol by `R⁻¹` turns the output into
a sum of packets `𝐞 ⟪R • k, x⟫ • 𝓕⁻ (η ↦ m (k + R⁻¹ • η) (ψ η • xₖ)) x`, `ψ = 𝓕 φ`, which differ
from `𝐞 ⟪R • k, x⟫ • φ x • m k xₖ` uniformly by the weighted oscillation of the symbol about `k`.
Multiplying by a cutoff that is one on the support of `φ` localizes this error to a set of fixed
measure, and periodic averaging identifies the limits of both sides.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.7 (restriction, and its use for periodic Littlewood–Paley
  decompositions in Theorems 5.7.10 and 5.7.12).
-/

public section

open MeasureTheory Filter Metric
open _root_.UnitAddTorus
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {C : ℝ≥0} {d : Type*} [Fintype d] {m : EuclideanSpace ℝ d → X →L[ℂ] Y}

/-- The Fourier mode `eₖ` evaluated at the projection of `R • x` is the plane wave
`𝐞 ⟪k, R • x⟫`. -/
private theorem mFourier_smul_coe (R : ℝ) (x : EuclideanSpace ℝ d) (k : d → ℤ) :
    mFourier k (fun i ↦ ((R • x) i : UnitAddCircle)) = (𝐞 ⟪latticePoint k, R • x⟫ : ℂ) := by
  rw [← UnitAddTorus.proj_eq_coe, UnitAddTorus.mFourier_proj, real_inner_comm]

/-- **Restriction of Euclidean multipliers to the torus.** Let `m` satisfy a Fourier multiplier
bound with constant `C` on Bochner `Lᵖ(ℝᵈ)`, `1 ≤ p < ∞`. If each lattice point `k ∈ s` is a
Lebesgue point of the orbit `ξ ↦ m ξ (c k)`, with value `m k (c k)`, then the lattice values of
the symbol satisfy the same bound on the trigonometric polynomial `∑ₖ eₖ ⊗ c k` of `Lᵖ(𝕋ᵈ; X)`. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le
    (h : FourierMultiplierBound p m C) (hp : 1 ≤ p) (hp' : p ≠ ∞) (s : Finset (d → ℤ))
    (c : (d → ℤ) → X)
    (hc : ∀ k ∈ s, Tendsto (fun r ↦ ⨍ ξ in ball (latticePoint k) r,
      ‖m ξ (c k) - m (latticePoint k) (c k)‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (latticePoint k) (c k)) p volume ≤
      C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨ψ, χ, hχ, hχ1, hχψ, hφ⟩ := exists_window_cutoff (V := EuclideanSpace ℝ d) hp0
  have hφp : MemLp (𝓕⁻ (ψ : EuclideanSpace ℝ d → ℂ)) p volume := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ ψ).memLp p hp0 volume
  -- The two trigonometric polynomials, as continuous functions on the torus.
  let P : C(UnitAddTorus d, X) := ⟨fun t ↦ ∑ k ∈ s, mFourier k t • c k, by fun_prop⟩
  let Q : C(UnitAddTorus d, Y) :=
    ⟨fun t ↦ ∑ k ∈ s, mFourier k t • m (latticePoint k) (c k), by fun_prop⟩
  -- Let the scale tend to infinity: periodic averaging identifies both sides, and the
  -- oscillation of the symbol about the lattice points disappears.
  have hδ := tendsto_finsetSum s fun k hk ↦
    tendsto_integral_norm_mul_norm_symbol_sub h.isFourierSymbol ψ (hc k hk)
  rw [Finset.sum_const_zero] at hδ
  have hQ := UnitAddTorus.tendsto_lpNorm_window_smul_periodic hp0 hp' hφp Q
  have hP := UnitAddTorus.tendsto_lpNorm_window_smul_periodic hp0 hp' hφp P
  simp only [Q, P, ContinuousMap.coe_mk] at hQ hP
  have hlim := le_of_tendsto_of_tendsto hQ ((hP.const_mul (C : ℝ)).add
    (hδ.mul_const (lpNorm χ p volume))) ((eventually_gt_atTop 0).mono fun R hR ↦
      by simpa only [mFourier_smul_coe] using
        lpNorm_smul_sum_comp_smul_le h hp ψ hχ hχ1 hχψ s latticePoint c hR)
  simp only [zero_mul, add_zero] at hlim
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [← ofReal_lpNorm (by simpa only [Q, ContinuousMap.coe_mk] using Q.memLp volume ℂ),
    ← ofReal_lpNorm (by simpa only [P, ContinuousMap.coe_mk] using P.memLp volume ℂ),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (by linarith) hφ)

/-- **Restriction to an affine lattice in period coordinates.** Sampling at `A k + b`, where
`A` is any invertible linear frequency map, preserves a Euclidean multiplier bound on finite
torus polynomials. Each sampled point need only be a Lebesgue point on the vector tested there.
For a period basis with matrix `B`, take `A = B⁻ᵀ` and `b = 0` to obtain the dual-lattice bound
with Haar probability in period coordinates. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le
    (h : FourierMultiplierBound p m C) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X)
    (hc : ∀ k ∈ s, Tendsto (fun r ↦ ⨍ ξ in ball (A (latticePoint k) + b) r,
      ‖m ξ (c k) - m (A (latticePoint k) + b) (c k)‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (A (latticePoint k) + b) (c k)) p volume ≤
      C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  apply (h.comp_affine A b).eLpNorm_sum_mFourier_smul_symbol_latticePoint_le hp hp' s c
  intro k hk
  have hmk := h.isFourierSymbol.memLp_top_apply (c k)
  exact A.tendsto_setAverage_ball_norm_sub_comp_affine volume b
    (hmk.locallyIntegrable le_top _) (hc k hk)

section Randomized

/-! ### Randomized restriction

A finite family of symbols satisfying a randomized estimate on `ℝᵈ`, with arbitrary random
coefficients `rⱼ ∈ Lᵖ(P)`, restricts to the torus with the same constant. The randomized
estimate is a Fourier multiplier bound for the single symbol `ξ ↦ ∑ⱼ rⱼ ⊗ m j ξ` with values in
`𝓛(X, Lᵖ(P; Y))`, so the restriction theorem above applies to it. -/

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

omit [CompleteSpace Y] in
/-- If continuous linear maps `L j : Y → Lᵖ(P; Y)` act as `y ↦ rⱼ • y`, then a finite sum of
their values is represented by the random sum `ω ↦ ∑ⱼ rⱼ ω • yⱼ`. -/
private theorem coeFn_sum_of_ae_eq_smul [Fact (1 ≤ p)] {r : ι → Ω → ℂ}
    {L : ι → Y →L[ℂ] Lp Y p P} (hL : ∀ j y, L j y =ᵐ[P] fun ω ↦ r j ω • y) (v : ι → Y) :
    ⇑(∑ j, L j (v j)) =ᵐ[P] fun ω ↦ ∑ j, r j ω • v j := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ L j (v j)),
    ae_all_iff.2 fun j ↦ hL j (v j)] with ω hω hω'
  rw [hω, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hω' j

omit [CompleteSpace Y] in
/-- If continuous linear maps `L j : Y → Lᵖ(P; Y)` act as `y ↦ rⱼ • y`, then the
`Lᵖ(μ; Lᵖ(P; Y))` seminorm of `x ↦ ∑ⱼ L j (u j x)` is the `Lᵖ(μ ⊗ P; Y)` seminorm of the joint
random sum. -/
private theorem eLpNorm_sum_of_ae_eq_smul [Fact (1 ≤ p)] [SFinite P] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {r : ι → Ω → ℂ} (hr : ∀ j, AEStronglyMeasurable (r j) P)
    {L : ι → Y →L[ℂ] Lp Y p P} (hL : ∀ j y, L j y =ᵐ[P] fun ω ↦ r j ω • y)
    {u : ι → α → Y} (hu : ∀ j, AEStronglyMeasurable (u j) μ) :
    eLpNorm (fun x ↦ ∑ j, L j (u j x)) p μ =
      eLpNorm (fun z : α × Ω ↦ ∑ j, r j z.2 • u j z.1) p (μ.prod P) := by
  have hjoint : AEStronglyMeasurable (fun z : α × Ω ↦ ∑ j, r j z.2 • u j z.1) (μ.prod P) :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hr j).comp_snd.smul (hu j).comp_fst
  have hF : AEStronglyMeasurable (fun x ↦ ∑ j, L j (u j x)) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (L j).continuous.comp_aestronglyMeasurable (hu j)
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hjoint, ← eLpNorm_eNorm _ hF]
  congr 1
  ext x
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_sum_of_ae_eq_smul hL fun j ↦ u j x)]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- At a common Lebesgue point of finitely many essentially bounded symbols, tested on one
vector, the images under finitely many continuous linear maps have a Lebesgue point there. -/
private theorem tendsto_setAverage_norm_sum_apply_sub {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] {m : ι → EuclideanSpace ℝ d → X →L[ℂ] Y}
    (hm : ∀ j, IsFourierSymbol volume (m j)) (L : ι → Y →L[ℂ] Z) (ζ : EuclideanSpace ℝ d)
    (x : X) (hc : ∀ j, Tendsto (fun ε ↦ ⨍ ξ in ball ζ ε, ‖m j ξ x - m j ζ x‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ⨍ ξ in ball ζ ε, ‖∑ j, L j (m j ξ x) - ∑ j, L j (m j ζ x)‖) (𝓝[>] 0)
      (𝓝 0) := by
  have hint (j : ι) (ε : ℝ) : IntegrableOn (fun ξ ↦ ‖L j‖ * ‖m j ξ x - m j ζ x‖) (ball ζ ε) :=
    Integrable.const_mul (IntegrableOn.mono_set (LocallyIntegrable.integrableOn_isCompact
      ((((hm j).memLp_top_apply x).locallyIntegrable le_top).sub
        (locallyIntegrable_const (m j ζ x))) (isCompact_closedBall ζ ε)).norm
          ball_subset_closedBall) _
  have hlim := tendsto_finsetSum Finset.univ fun j _ ↦ (hc j).const_mul ‖L j‖
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun ε ↦ average_nonneg fun _ ↦ norm_nonneg _) fun ε ↦ ?_
  dsimp only
  simp only [← average_const_mul]
  rw [← setAverage_finsetSum fun j _ ↦ hint j ε, setAverage_eq, setAverage_eq]
  refine smul_le_smul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_finsetSum' _ fun j _ ↦ hint j ε)
    (ae_of_all _ fun ξ ↦ ?_)) (inv_nonneg.2 measureReal_nonneg)
  dsimp only
  rw [Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← map_sub]
  exact (L j).le_opNorm _

/-- If continuous linear maps `L j : Y → Lᵖ(P; Y)` act as `y ↦ rⱼ • y`, then a randomized
estimate for a finite family of symbols is a Fourier multiplier bound for the
`Lᵖ(P; Y)`-valued symbol `ξ ↦ ∑ⱼ L j ∘ m j ξ`. -/
private theorem fourierMultiplierBound_sum_comp_of_ae_eq_smul [Fact (1 ≤ p)] [SFinite P]
    {m : ι → EuclideanSpace ℝ d → X →L[ℂ] Y}
    (hm : ∀ j, IsFourierSymbol volume (m j)) {r : ι → Ω → ℂ}
    (hr : ∀ j, AEStronglyMeasurable (r j) P) {L : ι → Y →L[ℂ] Lp Y p P}
    (hL : ∀ j y, L j y =ᵐ[P] fun ω ↦ r j ω • y)
    (h : ∀ a : EuclideanSpace ℝ d → X, Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : EuclideanSpace ℝ d × Ω ↦ ∑ j, r j z.2 • 𝓕⁻ (fun ξ ↦ m j ξ (a ξ)) z.1) p
        (volume.prod P) ≤ C * eLpNorm (𝓕⁻ a) p volume) :
    FourierMultiplierBound p (fun ξ ↦ ∑ j, (L j).comp (m j ξ)) C := by
  have happly (ξ : EuclideanSpace ℝ d) (x : X) :
      (∑ j, (L j).comp (m j ξ)) x = ∑ j, L j (m j ξ x) := by
    simp only [sum_apply, ContinuousLinearMap.comp_apply]
  refine ⟨isFourierSymbol_iff.2 ⟨?_, fun x ↦ ?_⟩, fun {a} ha hap ↦ ?_⟩
  · choose B hB using fun j ↦ (isFourierSymbol_iff.1 (hm j)).1
    refine ⟨∑ j, ‖L j‖ * B j, ?_⟩
    filter_upwards [ae_all_iff.2 hB] with ξ hξ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hξ j) (norm_nonneg _))
  · exact (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (L j).continuous.comp_aestronglyMeasurable ((isFourierSymbol_iff.1 (hm j)).2 x)).congr
        (ae_of_all _ fun ξ ↦ (happly ξ x).symm)
  -- The inverse transform of the `Lᵖ(P; Y)`-valued datum is the family of random sums of the
  -- inverse transforms of the scalar data.
  have hint (j : ι) := (hm j).integrable_apply ha
  have heq : 𝓕⁻ (fun ξ ↦ (∑ j, (L j).comp (m j ξ)) (a ξ)) =
      fun x ↦ ∑ j, L j (𝓕⁻ (fun ξ ↦ m j ξ (a ξ)) x) := by
    simp only [happly]
    rw [← Finset.sum_fn, Real.fourierInv_finsetSum _ fun j _ ↦ (L j).integrable_comp (hint j)]
    funext x
    simp only [Finset.sum_apply, (L _).fourierInv_comp (hint _)]
  have hle := (eLpNorm_sum_of_ae_eq_smul hr hL
    fun j ↦ (hint j).continuous_fourierInv.aestronglyMeasurable).trans_le (h a ha hap)
  rw [heq]
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
    (hle.trans_lt ?_), hle⟩
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hap.eLpNorm_lt_top

/-- **Randomized restriction to an affine lattice.** Let finitely many symbols `m j` satisfy
the randomized estimate
`‖∑ⱼ rⱼ ⊗ 𝓕⁻ (m j a)‖_{Lᵖ(ℝᵈ × Ω; Y)} ≤ C ‖𝓕⁻ a‖_{Lᵖ(ℝᵈ; X)}`
on Bochner `Lᵖ`, `1 ≤ p < ∞`, for random coefficients `rⱼ ∈ Lᵖ(P)` on an s-finite measure space.
If each sampled point `A k + b`, `k ∈ s`, is a Lebesgue point of every orbit `ξ ↦ m j ξ (c k)`,
then the sampled values satisfy the same randomized estimate on the trigonometric polynomial
`∑ₖ eₖ ⊗ c k` of `Lᵖ(𝕋ᵈ; X)`. The coefficients may be independent phases, signs or Gaussian
variables; for the indicator symbols of frequency bands this transfers Littlewood–Paley upper
estimates from `ℝᵈ` to the torus. -/
theorem eLpNorm_randomized_sum_mFourier_smul_symbol_affine_latticePoint_le [SFinite P]
    {m : ι → EuclideanSpace ℝ d → X →L[ℂ] Y}
    (hm : ∀ j, IsFourierSymbol volume (m j)) {r : ι → Ω → ℂ} (hr : ∀ j, MemLp (r j) p P)
    (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (h : ∀ a : EuclideanSpace ℝ d → X, Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : EuclideanSpace ℝ d × Ω ↦ ∑ j, r j z.2 • 𝓕⁻ (fun ξ ↦ m j ξ (a ξ)) z.1) p
        (volume.prod P) ≤ C * eLpNorm (𝓕⁻ a) p volume)
    (A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X)
    (hc : ∀ j, ∀ k ∈ s, Tendsto (fun ε ↦ ⨍ ξ in ball (A (latticePoint k) + b) ε,
      ‖m j ξ (c k) - m j (A (latticePoint k) + b) (c k)‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun z : UnitAddTorus d × Ω ↦
      ∑ j, r j z.2 • ∑ k ∈ s, mFourier k z.1 • m j (A (latticePoint k) + b) (c k)) p
        (volume.prod P) ≤
      C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  -- Multiplication by `rⱼ` maps `Y` into `Lᵖ(P; Y)`; the randomized estimate is a multiplier
  -- bound for the resulting `Lᵖ(P; Y)`-valued symbol, to which restriction applies.
  have hL (j : ι) : ∃ L : Y →L[ℂ] Lp Y p P, ∀ y, L y =ᵐ[P] fun ω ↦ r j ω • y :=
    ⟨((ContinuousLinearMap.lsmul ℂ ℂ).flip.compLpL₂ p P).flip ((hr j).toLp (r j)), fun y ↦ by
      filter_upwards [((ContinuousLinearMap.lsmul ℂ ℂ).flip y).coeFn_compLp ((hr j).toLp (r j)),
        (hr j).coeFn_toLp] with ω hω hω'
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply, hω,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, hω']⟩
  choose L hL using hL
  have hrm (j : ι) := (hr j).aestronglyMeasurable
  have hres := FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le
    (fourierMultiplierBound_sum_comp_of_ae_eq_smul hm hrm hL h) hp hp' A b s c fun k hk ↦ by
      simpa only [sum_apply, ContinuousLinearMap.comp_apply] using
        tendsto_setAverage_norm_sum_apply_sub hm L _ (c k) fun j ↦ hc j k hk
  have hpoly (j : ι) : AEStronglyMeasurable
      (fun t ↦ ∑ k ∈ s, mFourier k t • m j (A (latticePoint k) + b) (c k)) volume :=
    (continuous_finsetSum _ fun k _ ↦ by fun_prop).aestronglyMeasurable
  rw [← eLpNorm_sum_of_ae_eq_smul hrm hL hpoly]
  refine le_of_eq_of_le (congrArg (eLpNorm · p volume) (funext fun t ↦ ?_)) hres
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

/-- **Randomized restriction to the torus.** Let finitely many symbols `m j` satisfy the
randomized estimate
`‖∑ⱼ rⱼ ⊗ 𝓕⁻ (m j a)‖_{Lᵖ(ℝᵈ × Ω; Y)} ≤ C ‖𝓕⁻ a‖_{Lᵖ(ℝᵈ; X)}`
on Bochner `Lᵖ`, `1 ≤ p < ∞`, for random coefficients `rⱼ ∈ Lᵖ(P)` on an s-finite measure space.
If each lattice point `k ∈ s` is a Lebesgue point of every orbit `ξ ↦ m j ξ (c k)`, then the
lattice values satisfy the same randomized estimate on the trigonometric polynomial
`∑ₖ eₖ ⊗ c k` of `Lᵖ(𝕋ᵈ; X)`. -/
theorem eLpNorm_randomized_sum_mFourier_smul_symbol_latticePoint_le [SFinite P]
    {m : ι → EuclideanSpace ℝ d → X →L[ℂ] Y}
    (hm : ∀ j, IsFourierSymbol volume (m j)) {r : ι → Ω → ℂ} (hr : ∀ j, MemLp (r j) p P)
    (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (h : ∀ a : EuclideanSpace ℝ d → X, Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : EuclideanSpace ℝ d × Ω ↦ ∑ j, r j z.2 • 𝓕⁻ (fun ξ ↦ m j ξ (a ξ)) z.1) p
        (volume.prod P) ≤ C * eLpNorm (𝓕⁻ a) p volume)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X)
    (hc : ∀ j, ∀ k ∈ s, Tendsto (fun ε ↦ ⨍ ξ in ball (latticePoint k) ε,
      ‖m j ξ (c k) - m j (latticePoint k) (c k)‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun z : UnitAddTorus d × Ω ↦
      ∑ j, r j z.2 • ∑ k ∈ s, mFourier k z.1 • m j (latticePoint k) (c k)) p (volume.prod P) ≤
      C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  simpa only [ContinuousLinearEquiv.refl_apply, add_zero] using
    eLpNorm_randomized_sum_mFourier_smul_symbol_affine_latticePoint_le hm hr hp hp' h
      (ContinuousLinearEquiv.refl ℝ _) 0 s c (by simpa only [ContinuousLinearEquiv.refl_apply,
        add_zero] using hc)

omit [CompleteSpace X] in
/-- Off the frontier of `S`, the projection symbol `ξ ↦ 𝟙_S ξ • id` is locally constant, so
every point outside the frontier is a Lebesgue point of all its orbits. -/
private theorem tendsto_setAverage_norm_indicator_id_sub {S : Set (EuclideanSpace ℝ d)}
    {ζ : EuclideanSpace ℝ d} (hζ : ζ ∉ frontier S) (x : X) :
    Tendsto (fun ε ↦ ⨍ ξ in ball ζ ε, ‖S.indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ x -
      S.indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ζ x‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ ξ ∈ ball ζ δ, (ξ ∈ S ↔ ζ ∈ S) := by
    rcases (compl_frontier_eq_union_interior (s := S) ▸ hζ : ζ ∈ interior S ∪ interior Sᶜ)
      with h | h
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
      exact ⟨δ, hδ, fun ξ hξ ↦ iff_of_true (hsub hξ) (interior_subset h)⟩
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
      exact ⟨δ, hδ, fun ξ hξ ↦ iff_of_false (hsub hξ) (interior_subset h)⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hzero : Set.EqOn (fun ξ ↦ ‖S.indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ x -
      S.indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ζ x‖) (fun _ ↦ (0 : ℝ)) (ball ζ ε) := by
    intro ξ hξ
    by_cases hζS : ζ ∈ S
    · simp [hζS, (hball ξ (ball_subset_ball hε.2.le hξ)).2 hζS]
    · simp [hζS, mt (hball ξ (ball_subset_ball hε.2.le hξ)).1 hζS]
  rw [setAverage_eq, setIntegral_congr_fun measurableSet_ball hzero, integral_zero, smul_zero]

/-- **Randomized restriction of frequency projections.** Let measurable frequency sets `S j`
satisfy the randomized estimate
`‖∑ⱼ rⱼ ⊗ 𝓕⁻ (𝟙_{S j} a)‖_{Lᵖ(ℝᵈ × Ω; X)} ≤ C ‖𝓕⁻ a‖_{Lᵖ(ℝᵈ; X)}`
on Bochner `Lᵖ`, `1 ≤ p < ∞`, for random coefficients `rⱼ ∈ Lᵖ(P)` on an s-finite measure space.
If no sampled point `A k + b`, `k ∈ s`, lies on the frontier of any `S j`, then the trigonometric
polynomial `f = ∑ₖ eₖ ⊗ c k` of `Lᵖ(𝕋ᵈ; X)` satisfies the same estimate for its projections onto
the frequencies `k` with `A k + b ∈ S j`. Dilating the sets before sampling moves the frontiers
off a given finite set of frequencies. -/
theorem eLpNorm_randomized_sum_mFourier_smul_indicator_affine_latticePoint_le [SFinite P]
    {S : ι → Set (EuclideanSpace ℝ d)} (hS : ∀ j, MeasurableSet (S j)) {r : ι → Ω → ℂ}
    (hr : ∀ j, MemLp (r j) p P) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (h : ∀ a : EuclideanSpace ℝ d → X, Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : EuclideanSpace ℝ d × Ω ↦ ∑ j, r j z.2 • 𝓕⁻ ((S j).indicator a) z.1) p
        (volume.prod P) ≤ C * eLpNorm (𝓕⁻ a) p volume)
    (A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X)
    (hs : ∀ j, ∀ k ∈ s, A (latticePoint k) + b ∉ frontier (S j)) :
    eLpNorm (fun z : UnitAddTorus d × Ω ↦ ∑ j, r j z.2 •
      ∑ k ∈ s, mFourier k z.1 • {k | A (latticePoint k) + b ∈ S j}.indicator c k) p
        (volume.prod P) ≤
      C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  have happ (j : ι) (ξ : EuclideanSpace ℝ d) (x : X) :
      (S j).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ x = (S j).indicator (fun _ ↦ x) ξ := by
    by_cases hξ : ξ ∈ S j <;> simp [hξ]
  have happ' (j : ι) (a : EuclideanSpace ℝ d → X) (ξ : EuclideanSpace ℝ d) :
      (S j).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ (a ξ) = (S j).indicator a ξ := by
    by_cases hξ : ξ ∈ S j <;> simp [hξ]
  have hm (j : ι) : IsFourierSymbol volume
      fun ξ ↦ (S j).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ := by
    refine isFourierSymbol_iff.2 ⟨⟨1, ae_of_all _ fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
    · exact (norm_indicator_le_norm_self _ ξ).trans (ContinuousLinearMap.norm_id_le)
    · simpa only [happ] using aestronglyMeasurable_const.indicator (hS j)
  have key := eLpNorm_randomized_sum_mFourier_smul_symbol_affine_latticePoint_le hm hr hp hp'
    (fun a ha hap ↦ by simpa only [happ'] using h a ha hap) A b s c
    fun j k hk ↦ tendsto_setAverage_norm_indicator_id_sub (hs j k hk) (c k)
  refine le_of_eq_of_le (congrArg (eLpNorm · p _) (funext fun z ↦ Finset.sum_congr rfl
    fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))) key
  by_cases hk : A (latticePoint k) + b ∈ S j <;> simp [hk]

end Randomized

end TauCeti
