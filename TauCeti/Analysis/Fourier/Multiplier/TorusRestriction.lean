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
import TauCeti.Analysis.Distribution.SchwartzSpace.ApproximateIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.Averaging.Continuous
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Covering.Affine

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

## Implementation notes

The multiplier is tested on the windowed polynomials `x ↦ φ x • P (R • x)`, where `φ` is a
compactly supported smooth window and `R → ∞`. Dilating the symbol by `R⁻¹` turns the output into
a sum of packets `𝐞 ⟪R • k, x⟫ • 𝓕⁻ (η ↦ m (k + R⁻¹ • η) (ψ η • xₖ)) x`, `ψ = 𝓕 φ`, which differ
from `𝐞 ⟪R • k, x⟫ • φ x • m k xₖ` uniformly by the weighted oscillation of the symbol about `k`.
Multiplying by a cutoff that is one on the support of `φ` localizes this error to a set of fixed
measure, and periodic averaging identifies the limits of both sides.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.7.
-/

public section

open MeasureTheory Filter Metric
open _root_.UnitAddTorus
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {C : ℝ≥0}

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A symbol applied to a finite sum of translated Schwartz packets has inverse transform the
sum of the modulated packets of the translated symbols. -/
private theorem fourierInv_symbol_sum_comp_sub_smul_const {n : V → X →L[ℂ] Y}
    (hn : IsFourierSymbol volume n) {ι : Type*} (ψ : 𝓢(V, ℂ)) (s : Finset ι) (b : ι → V)
    (c : ι → X) :
    𝓕⁻ (fun ξ ↦ n ξ ((∑ k ∈ s, fun ξ ↦ ψ (ξ - b k) • c k) ξ)) =
      fun x ↦ ∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • 𝓕⁻ (fun η ↦ n (η + b k) (ψ η • c k)) x := by
  have hsum : (fun ξ ↦ n ξ ((∑ k ∈ s, fun ξ ↦ ψ (ξ - b k) • c k) ξ)) =
      ∑ k ∈ s, fun ξ ↦ n ξ (ψ (ξ - b k) • c k) := by
    ext ξ
    simp only [Finset.sum_apply, map_sum]
  rw [hsum, Real.fourierInv_finsetSum s fun k _ ↦
    hn.integrable_apply ((ψ.integrable.comp_sub_right (b k)).smul_const (c k))]
  ext x
  refine (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simpa only [sub_add_cancel, Circle.smul_def] using
    fourierInv_comp_sub_const (fun η ↦ n (η + b k) (ψ η • c k)) (b k) x

omit [CompleteSpace X] in
/-- A Schwartz packet of a translated symbol differs from the packet with constant amplitude `y`
by at most the weighted oscillation of the symbol about `y`, uniformly in space. -/
private theorem norm_fourierInv_symbol_comp_add_sub_le {n : V → X →L[ℂ] Y}
    (hn : IsFourierSymbol volume n) (ψ : 𝓢(V, ℂ)) (b : V) (c : X) (y : Y) (x : V) :
    ‖𝓕⁻ (fun η ↦ n (η + b) (ψ η • c)) x - 𝓕⁻ (ψ : V → ℂ) x • y‖ ≤
      ∫ η, ‖ψ η‖ * ‖n (η + b) c - y‖ := by
  have h1 : Integrable (fun η ↦ n (η + b) (ψ η • c)) := by
    simpa only [add_sub_cancel_right] using
      (hn.integrable_apply ((ψ.integrable.comp_sub_right b).smul_const c)).comp_add_right b
  have h2 : Integrable (fun η ↦ ψ η • y) := ψ.integrable.smul_const y
  rw [← fourierInv_smul_const, ← Pi.sub_apply, ← h1.fourierInv_sub h2,
    Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ _).trans_eq
    (integral_congr_ae (.of_forall fun η ↦ ?_))
  simp only [Pi.sub_apply, map_smul, ← smul_sub, norm_smul]

/-- The packet estimate behind the restriction theorem. A multiplier bound for `n`, tested on the
modulated packets `x ↦ 𝐞 ⟪b k, x⟫ • 𝓕⁻ ψ x • c k`, controls the packets with amplitudes `y k`,
up to the weighted oscillation of `n` about the frequencies `b k`, localized by a cutoff `χ` that
is one on the support of `𝓕⁻ ψ`. -/
private theorem lpNorm_smul_sum_le_of_fourierMultiplierBound {n : V → X →L[ℂ] Y}
    (h : FourierMultiplierBound p n C) (hp : 1 ≤ p) (ψ : 𝓢(V, ℂ)) {χ : V → ℂ}
    (hχ : MemLp χ p volume) (hχ1 : ∀ x, ‖χ x‖ ≤ 1)
    (hχψ : ∀ x, χ x * 𝓕⁻ (ψ : V → ℂ) x = 𝓕⁻ (ψ : V → ℂ) x)
    {ι : Type*} (s : Finset ι) (b : ι → V) (c : ι → X) (y : ι → Y) :
    lpNorm (fun x ↦ 𝓕⁻ (ψ : V → ℂ) x • ∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • y k) p volume ≤
      C * lpNorm (fun x ↦ 𝓕⁻ (ψ : V → ℂ) x • ∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • c k) p volume +
        (∑ k ∈ s, ∫ η, ‖ψ η‖ * ‖n (η + b k) (c k) - y k‖) * lpNorm χ p volume := by
  let U : ι → V → Y := fun k ↦ 𝓕⁻ (fun η ↦ n (η + b k) (ψ η • c k))
  set δ := ∑ k ∈ s, ∫ η, ‖ψ η‖ * ‖n (η + b k) (c k) - y k‖
  -- Test the multiplier bound on the sum of the translated packets.
  have hinp : MemLp (𝓕⁻ (∑ k ∈ s, fun ξ ↦ ψ (ξ - b k) • c k)) p volume := by
    rw [Finset.fourierInv_sum_comp_sub_smul_const ψ.integrable, ← SchwartzMap.fourierInv_coe]
    exact ((𝓕⁻ ψ).memLp p (zero_lt_one.trans_le hp).ne' volume).smul
      (memLp_top_of_bound (by fun_prop) (∑ k ∈ s, ‖c k‖) (.of_forall fun x ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Circle.norm_coe, one_mul])))
  obtain ⟨houtp, hle⟩ := h.memLp_and_eLpNorm_le (integrable_finsetSum' s fun k _ ↦
    (ψ.integrable.comp_sub_right (b k)).smul_const (c k)) hinp
  rw [fourierInv_symbol_sum_comp_sub_smul_const h.isFourierSymbol] at houtp hle
  rw [Finset.fourierInv_sum_comp_sub_smul_const ψ.integrable] at hle hinp
  have hlp := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hinp.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm, toReal_eLpNorm] at hlp
  -- The cutoff is one where the window lives, so it does not see the restricted packets.
  have hpt (x : V) : ‖𝓕⁻ (ψ : V → ℂ) x • ∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • y k‖ ≤
      ‖∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • U k x‖ + δ * ‖χ x‖ := by
    have heq : 𝓕⁻ (ψ : V → ℂ) x • ∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • y k =
        χ x • ∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • U k x -
          χ x • ∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • (U k x - 𝓕⁻ (ψ : V → ℂ) x • y k) := by
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      simp only [← smul_sub, sub_sub_cancel, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [smul_smul]
      congr 1
      linear_combination -(𝐞 ⟪b k, x⟫ : ℂ) * hχψ x
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
    · rw [norm_smul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_)) (norm_nonneg _)
      rw [norm_smul, Circle.norm_coe, one_mul]
      exact norm_fourierInv_symbol_comp_add_sub_le h.isFourierSymbol ψ (b k) (c k) (y k) x
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  calc lpNorm (fun x ↦ 𝓕⁻ (ψ : V → ℂ) x • ∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • y k) p volume
      ≤ lpNorm (fun x ↦ ‖∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • U k x‖ + δ • ‖χ x‖) p volume :=
        lpNorm_mono_real (houtp.norm.add (hχ.norm.const_smul δ)) hpt
    _ ≤ lpNorm (fun x ↦ ‖∑ k ∈ s, (𝐞 ⟪b k, x⟫ : ℂ) • U k x‖) p volume +
          lpNorm (δ • fun x ↦ ‖χ x‖) p volume :=
        lpNorm_add_le houtp.norm hp
    _ ≤ _ := by
      rw [lpNorm_norm houtp.aestronglyMeasurable, lpNorm_const_smul_of_nonneg hδ0,
        lpNorm_norm hχ.aestronglyMeasurable]
      gcongr

/-- A Schwartz window `𝓕⁻ ψ` with nonzero `Lᵖ` norm, and a cutoff `χ` of modulus at most one in
`Lᵖ` that is one on the support of the window. -/
private theorem exists_window_cutoff (hp : p ≠ 0) :
    ∃ (ψ : 𝓢(V, ℂ)) (χ : V → ℂ), MemLp χ p volume ∧ (∀ x, ‖χ x‖ ≤ 1) ∧
      (∀ x, χ x * 𝓕⁻ (ψ : V → ℂ) x = 𝓕⁻ (ψ : V → ℂ) x) ∧
      0 < lpNorm (𝓕⁻ (ψ : V → ℂ)) p volume := by
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  let b' : ContDiffBump (0 : V) := ⟨2, 3, two_pos, by norm_num⟩
  let φ : 𝓢(V, ℂ) := b.lowPassSchwartz one_ne_zero
  have hψ : 𝓕⁻ ((𝓕 φ : 𝓢(V, ℂ)) : V → ℂ) = φ := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  have hφ (x : V) : φ x = (b x : ℂ) := by
    simp [φ]
  refine ⟨𝓕 φ, fun x ↦ (b' x : ℂ), ?_, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp b'.continuous).memLp_of_hasCompactSupport
      (b'.hasCompactSupport.comp_left Complex.ofReal_zero)
  · rw [Complex.norm_real, Real.norm_of_nonneg b'.nonneg]
    exact b'.le_one
  · rw [hψ, hφ]
    by_cases hx : b x = 0
    · simp [hx]
    · have hx2 : x ∈ ball (0 : V) 2 := by
        rw [← b.support_eq]
        exact hx
      simp [b'.one_of_mem_closedBall (ball_subset_closedBall hx2)]
  · rw [hψ]
    have hφp : MemLp (φ : V → ℂ) p volume := φ.memLp p hp volume
    refine lt_of_le_of_ne lpNorm_nonneg fun h0 ↦ ?_
    have hae := (lpNorm_eq_zero hφp hp).mp h0.symm
    have h00 : φ 0 = 0 := congrFun ((φ.continuous.ae_eq_iff_eq volume continuous_const).mp hae) 0
    rw [hφ, b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)] at h00
    simp at h00

variable {d : Type*} [Fintype d] {m : EuclideanSpace ℝ d → X →L[ℂ] Y}

/-- The Fourier mode `eₖ` evaluated at the projection of `R • x` is the plane wave
`𝐞 ⟪R • k, x⟫`. -/
private theorem mFourier_smul_coe (R : ℝ) (x : EuclideanSpace ℝ d) (k : d → ℤ) :
    mFourier k (fun i ↦ ((R • x) i : UnitAddCircle)) = (𝐞 ⟪R • latticePoint k, x⟫ : ℂ) := by
  rw [← UnitAddTorus.proj_eq_coe, UnitAddTorus.mFourier_proj, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm]

/-- The packet estimate at the scale `R`, for the symbol dilated by `R⁻¹` and the frequencies
`R • k`, written on the dilated trigonometric polynomials. -/
private theorem lpNorm_smul_sum_mFourier_le (h : FourierMultiplierBound p m C) (hp : 1 ≤ p)
    (ψ : 𝓢(EuclideanSpace ℝ d, ℂ)) {χ : EuclideanSpace ℝ d → ℂ} (hχ : MemLp χ p volume)
    (hχ1 : ∀ x, ‖χ x‖ ≤ 1)
    (hχψ : ∀ x, χ x * 𝓕⁻ (ψ : EuclideanSpace ℝ d → ℂ) x = 𝓕⁻ (ψ : EuclideanSpace ℝ d → ℂ) x)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X) {R : ℝ} (hR : 0 < R) :
    lpNorm (fun x ↦ 𝓕⁻ (ψ : EuclideanSpace ℝ d → ℂ) x • ∑ k ∈ s,
        mFourier k (fun i ↦ ((R • x) i : UnitAddCircle)) • m (latticePoint k) (c k)) p volume ≤
      C * lpNorm (fun x ↦ 𝓕⁻ (ψ : EuclideanSpace ℝ d → ℂ) x • ∑ k ∈ s,
        mFourier k (fun i ↦ ((R • x) i : UnitAddCircle)) • c k) p volume +
      (∑ k ∈ s, ∫ η, ‖ψ η‖ *
        ‖m (latticePoint k + R⁻¹ • η) (c k) - m (latticePoint k) (c k)‖) * lpNorm χ p volume := by
  let A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
    Units.mk0 R⁻¹ (inv_ne_zero hR.ne') • ContinuousLinearEquiv.refl ℝ _
  have hb := lpNorm_smul_sum_le_of_fourierMultiplierBound (h.comp_affine A 0) hp ψ hχ hχ1 hχψ s
    (fun k ↦ R • latticePoint k) c (fun k ↦ m (latticePoint k) (c k))
  have hsym (k : d → ℤ) (η : EuclideanSpace ℝ d) :
      A (η + R • latticePoint k) + 0 = latticePoint k + R⁻¹ • η := by
    simp [A, smul_add, inv_smul_smul₀ hR.ne', add_comm]
  simpa only [hsym, mFourier_smul_coe] using hb

omit [CompleteSpace X] [CompleteSpace Y] in
/-- At a Lebesgue point `k` of the orbit `ξ ↦ m ξ x` of a Fourier symbol, the weighted
oscillation of the dilated symbol against a Schwartz weight tends to zero. -/
private theorem tendsto_integral_norm_mul_norm_symbol_sub (h : IsFourierSymbol volume m)
    (ψ : 𝓢(EuclideanSpace ℝ d, ℂ)) {k : EuclideanSpace ℝ d} {x : X}
    (hk : Tendsto (fun r ↦ ⨍ ξ in ball k r, ‖m ξ x - m k x‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ η, ‖ψ η‖ * ‖m (k + R⁻¹ • η) x - m k x‖) atTop (𝓝 0) := by
  obtain ⟨⟨B, hB⟩, hmeas⟩ := isFourierSymbol_iff.mp h
  exact (SchwartzMap.tendsto_integral_norm_mul_norm_comp_add_smul_sub volume ψ le_top
    (memLp_top_of_bound (hmeas x) (B * ‖x‖) (hB.mono fun ξ hξ ↦ (m ξ).le_of_opNorm_le hξ x))
    hk).comp tendsto_inv_atTop_nhdsGT_zero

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
      lpNorm_smul_sum_mFourier_le h hp ψ hχ hχ1 hχψ s c hR)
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
  obtain ⟨⟨B, hB⟩, hm⟩ := isFourierSymbol_iff.mp h.isFourierSymbol
  apply (h.comp_affine A b).eLpNorm_sum_mFourier_smul_symbol_latticePoint_le hp hp' s c
  intro k hk
  have hmk : MemLp (fun ξ ↦ m ξ (c k)) ∞ volume :=
    memLp_top_of_bound (hm (c k)) (B * ‖c k‖)
      (hB.mono fun ξ hξ ↦ (m ξ).le_of_opNorm_le hξ (c k))
  exact A.tendsto_setAverage_ball_norm_sub_comp_affine volume b
    (hmk.locallyIntegrable le_top _) (hc k hk)

end TauCeti
