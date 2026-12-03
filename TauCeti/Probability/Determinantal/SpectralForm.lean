/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.Matrix

/-!
# Spectral forms of kernels on windows

A kernel `K : S → S → 𝕜` on a measure space `(S, μ)` has a *spectral form* on a set `W` when,
on a subset of `W` of full measure (the carrier), it is the pointwise sum
`K x y = ∑ₖ λₖ φₖ(x) conj (φₖ(y))` of nonnegative summable eigenvalues `λₖ` and measurable
square-integrable eigenfunctions `φₖ` that are orthonormal in `L²(μ|W)` where `λₖ ≠ 0`. The
expansion holds at every pair of points of the carrier, the diagonal included: this fixes the
kernel on the diagonal, not only up to a null set of pairs, which is what the determinants
`det [K (xᵢ, xⱼ)]` of the theory of determinantal point processes see.

A kernel is a *spectral kernel* (`TauCeti.IsSpectralKernel`) when it has a spectral form on every
bounded window, a measurable set with compact closure. This file proves the two properties of
spectral kernels on which the moment theory of determinantal point processes rests:

* the integral of the diagonal over a window is the sum of the eigenvalues
  (`TauCeti.SpectralForm.lintegral_re_apply_self`), so the diagonal is locally integrable
  (`TauCeti.IsSpectralKernel.isLocallyIntegrableDiagonal`);
* every kernel matrix `[K (xᵢ, xⱼ)]` at points of a carrier is positive semidefinite, as a sum of
  positive semidefinite rank-one matrices (`TauCeti.SpectralForm.posSemidef_submatrix`), so on a
  σ-compact space the kernel matrices are positive semidefinite at almost every tuple of points
  (`TauCeti.IsSpectralKernel.isAEPSDKernel`).

The rank-one kernels `φ(x) conj (φ(y))` of locally square-integrable `φ` are spectral kernels
(`TauCeti.isSpectralKernel_mul_conj`).

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Assumption 4.2.3
  (p. 51) and (4.2.12) (p. 52).
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2024), Definitions 5.2.10–5.2.11 (pp. 244–245).
-/

public section

noncomputable section

open MeasureTheory Matrix Filter ComplexConjugate
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S]

/-- A spectral form of the kernel `K` on the set `W`: nonnegative summable eigenvalues,
measurable eigenfunctions in `L²(μ|W)` that are orthonormal where the eigenvalue is nonzero, and
a carrier of full measure in `W` on which `K x y = ∑ₖ λₖ φₖ(x) conj (φₖ(y))` at every pair of
points. -/
structure SpectralForm (K : S → S → 𝕜) (μ : Measure S) (W : Set S) where
  /-- The eigenvalues, with multiplicity. -/
  eigenvalue : ℕ → ℝ
  /-- The eigenfunctions. -/
  eigenfunction : ℕ → S → 𝕜
  eigenvalue_nonneg : ∀ k, 0 ≤ eigenvalue k
  summable_eigenvalue : Summable eigenvalue
  measurable_eigenfunction : ∀ k, Measurable (eigenfunction k)
  memLp_eigenfunction : ∀ k, MemLp (eigenfunction k) 2 (μ.restrict W)
  orthonormal : ∀ i j, eigenvalue i ≠ 0 → eigenvalue j ≠ 0 →
    ∫ x in W, conj (eigenfunction i x) * eigenfunction j x ∂μ = if i = j then 1 else 0
  /-- A subset of `W` of full measure on which the expansion holds pointwise. -/
  carrier : Set S
  carrier_subset : carrier ⊆ W
  measure_diff_carrier : μ (W \ carrier) = 0
  hasSum : ∀ x ∈ carrier, ∀ y ∈ carrier,
    HasSum (fun k ↦ (eigenvalue k : 𝕜) * eigenfunction k x * conj (eigenfunction k y)) (K x y)

namespace SpectralForm

variable {K : S → S → 𝕜} {μ : Measure S} {W : Set S} (F : SpectralForm K μ W)

/-- Almost every point of a measurable window lies in the carrier. -/
theorem ae_mem_carrier (hW : MeasurableSet W) : ∀ᵐ x ∂μ.restrict W, x ∈ F.carrier := by
  rw [ae_restrict_iff' hW]
  refine measure_mono_null (fun x hx ↦ ?_) F.measure_diff_carrier
  by_contra h
  exact hx fun hxW ↦ by_contra fun h' ↦ h ⟨hxW, h'⟩

/-- On the carrier the diagonal is the series `∑ₖ λₖ ‖φₖ(x)‖²` of real numbers. -/
theorem hasSum_apply_self {x : S} (hx : x ∈ F.carrier) :
    HasSum (fun k ↦ ((F.eigenvalue k * ‖F.eigenfunction k x‖ ^ 2 : ℝ) : 𝕜)) (K x x) := by
  convert F.hasSum x hx x hx using 2 with k
  rw [mul_assoc, RCLike.mul_conj]
  norm_cast

/-- On the carrier the real part of the diagonal is the series `∑ₖ λₖ ‖φₖ(x)‖²`. -/
theorem hasSum_re_apply_self {x : S} (hx : x ∈ F.carrier) :
    HasSum (fun k ↦ F.eigenvalue k * ‖F.eigenfunction k x‖ ^ 2) (RCLike.re (K x x)) := by
  simpa using RCLike.hasSum_re 𝕜 (F.hasSum_apply_self hx)

/-- On the carrier the diagonal is real. -/
theorem ofReal_re_apply_self {x : S} (hx : x ∈ F.carrier) :
    ((RCLike.re (K x x) : ℝ) : 𝕜) = K x x :=
  ((RCLike.hasSum_ofReal 𝕜).2 (F.hasSum_re_apply_self hx)).unique (F.hasSum_apply_self hx)

/-- An eigenfunction with nonzero eigenvalue has unit norm in `L²(μ|W)`. -/
theorem lintegral_enorm_eigenfunction_sq {k : ℕ} (hk : F.eigenvalue k ≠ 0) :
    ∫⁻ x in W, ‖F.eigenfunction k x‖ₑ ^ 2 ∂μ = 1 := by
  have h := F.orthonormal k k hk hk
  simp only [ite_true, RCLike.conj_mul] at h
  have hint : ∫ x in W, ‖F.eigenfunction k x‖ ^ 2 ∂μ = 1 := by
    have h' : ((∫ x in W, ‖F.eigenfunction k x‖ ^ 2 ∂μ : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
      rw [← integral_ofReal]
      push_cast
      exact h
    exact_mod_cast h'
  have hi : Integrable (fun x ↦ ‖F.eigenfunction k x‖ ^ 2) (μ.restrict W) :=
    (memLp_two_iff_integrable_sq_norm (F.measurable_eigenfunction k).aestronglyMeasurable).1
      (F.memLp_eigenfunction k)
  rw [← ENNReal.ofReal_one, ← hint,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The trace of a spectral form**: the integral of the diagonal over the window is the sum of
the eigenvalues. -/
theorem lintegral_re_apply_self (hW : MeasurableSet W) :
    ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ = ∑' k, ENNReal.ofReal (F.eigenvalue k) := by
  calc ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ
      = ∫⁻ x in W, ∑' k, ENNReal.ofReal (F.eigenvalue k) * ‖F.eigenfunction k x‖ₑ ^ 2 ∂μ := by
        refine lintegral_congr_ae ((F.ae_mem_carrier hW).mono fun x hx ↦ ?_)
        dsimp only
        have h := F.hasSum_re_apply_self hx
        rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (F.eigenvalue_nonneg k) (by positivity)) h.summable]
        simp_rw [ENNReal.ofReal_mul (F.eigenvalue_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm]
    _ = ∑' k, ∫⁻ x in W, ENNReal.ofReal (F.eigenvalue k) * ‖F.eigenfunction k x‖ₑ ^ 2 ∂μ :=
        lintegral_tsum fun k ↦
          (((F.measurable_eigenfunction k).eNorm.pow_const 2).const_mul _).aemeasurable
    _ = ∑' k, ENNReal.ofReal (F.eigenvalue k) := by
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_const_mul _ ((F.measurable_eigenfunction k).eNorm.pow_const 2)]
        by_cases hk : F.eigenvalue k = 0
        · simp [hk]
        · rw [F.lintegral_enorm_eigenfunction_sq hk, mul_one]

/-- The integral of the diagonal over the window is finite. -/
theorem lintegral_re_apply_self_lt_top (F : SpectralForm K μ W) (hW : MeasurableSet W) :
    ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ < ∞ := by
  rw [F.lintegral_re_apply_self hW,
    ← ENNReal.ofReal_tsum_of_nonneg F.eigenvalue_nonneg F.summable_eigenvalue]
  exact ENNReal.ofReal_lt_top

/-- **Kernel matrices on the carrier are positive semidefinite**: at any family of points of the
carrier, repeated points allowed, `[K (xᵢ, xⱼ)]` is the sum of the positive semidefinite rank-one
matrices `λₖ [φₖ(xᵢ) conj (φₖ(xⱼ))]`. -/
theorem posSemidef_submatrix {ι : Type*} (x : ι → S) (hx : ∀ i, x i ∈ F.carrier) :
    ((Matrix.of K).submatrix x x).PosSemidef := by
  have h : HasSum (fun k ↦ F.eigenvalue k •
      vecMulVec (fun i ↦ F.eigenfunction k (x i)) (star fun i ↦ F.eigenfunction k (x i)))
      ((Matrix.of K).submatrix x x) :=
    Pi.hasSum.2 fun i ↦ Pi.hasSum.2 fun j ↦ by
      simpa [vecMulVec_apply, RCLike.real_smul_eq_coe_mul, mul_assoc]
        using F.hasSum _ (hx i) _ (hx j)
  exact PosSemidef.of_hasSum h fun k ↦
    (posSemidef_vecMulVec_self_star _).smul (F.eigenvalue_nonneg k)

end SpectralForm

/-- A rank-one kernel `φ(x) conj (φ(y))` with `φ` square-integrable on `W` has a spectral form
on `W`, with the single eigenvalue `∫_W ‖φ‖²` and the normalized eigenfunction. -/
theorem nonempty_spectralForm_mul_conj {μ : Measure S} {W : Set S} {φ : S → 𝕜}
    (hφm : Measurable φ) (hφ : MemLp φ 2 (μ.restrict W)) :
    Nonempty (SpectralForm (fun x y ↦ φ x * conj (φ y)) μ W) := by
  set c : ℝ := ∫ x in W, ‖φ x‖ ^ 2 ∂μ with hc_def
  have hi : Integrable (fun x ↦ ‖φ x‖ ^ 2) (μ.restrict W) :=
    (memLp_two_iff_integrable_sq_norm hφm.aestronglyMeasurable).1 hφ
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ by positivity
  -- the normalizing constant `a = c^{-1/2}` satisfies `c a² = 1` when `c ≠ 0`
  set a : 𝕜 := (((Real.sqrt c)⁻¹ : ℝ) : 𝕜)
  have ha : c ≠ 0 → c * ‖a‖ ^ 2 = 1 := fun h ↦ by
    rw [RCLike.norm_ofReal, abs_inv, abs_of_nonneg (Real.sqrt_nonneg c), inv_pow,
      Real.sq_sqrt hc, mul_inv_cancel₀ h]
  refine ⟨{
    eigenvalue := fun k ↦ if k = 0 then c else 0
    eigenfunction := fun _ x ↦ a * φ x
    eigenvalue_nonneg := fun k ↦ by split_ifs <;> simp [hc]
    summable_eigenvalue := (hasSum_ite_eq 0 c).summable
    measurable_eigenfunction := fun _ ↦ measurable_const.mul hφm
    memLp_eigenfunction := fun _ ↦ hφ.const_mul a
    orthonormal := fun i j hi' hj' ↦ ?_
    carrier := {x | x ∈ W ∧ (c = 0 → φ x = 0)}
    carrier_subset := fun _ hx ↦ hx.1
    measure_diff_carrier := ?_
    hasSum := fun x hx y _ ↦ ?_ }⟩
  · obtain rfl : i = 0 := by by_contra h; simp [h] at hi'
    obtain rfl : j = 0 := by by_contra h; simp [h] at hj'
    have hc0 : c ≠ 0 := by simpa using hi'
    simp_rw [ite_true, map_mul, mul_mul_mul_comm _ _ a, RCLike.conj_mul, integral_const_mul,
      ← RCLike.ofReal_pow, integral_ofReal, ← hc_def]
    exact_mod_cast (mul_comm c _).symm.trans (ha hc0)
  · by_cases hc0 : c = 0
    · have hae : (fun x ↦ ‖φ x‖ ^ 2) =ᵐ[μ.restrict W] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hi).1 hc0
      have hnull : μ.restrict W {x | φ x = 0}ᶜ = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae] with x hx
        simpa using hx
      rw [Measure.restrict_apply (measurableSet_eq_fun hφm measurable_const).compl] at hnull
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      exact ⟨fun h ↦ hx.2 ⟨hx.1, fun _ ↦ h⟩, hx.1⟩
    · exact measure_mono_null (fun x hx ↦ hx.2 ⟨hx.1, fun h ↦ (hc0 h).elim⟩) measure_empty
  · convert hasSum_ite_eq 0 ((c : 𝕜) * (a * φ x) * conj (a * φ y)) using 1
    · ext k
      split_ifs <;> simp
    · by_cases hc0 : c = 0
      · simp [hx.2 hc0]
      · have h1 : (c : 𝕜) * (a * conj a) = 1 := by
          rw [RCLike.mul_conj]
          exact_mod_cast ha hc0
        rw [map_mul]
        linear_combination -(φ x * conj (φ y)) * h1

/-- The kernel matrices `[K (xᵢ, xⱼ)]` are positive semidefinite at almost every tuple of
points. -/
def IsAEPSDKernel (K : S → S → 𝕜) (μ : Measure S) : Prop :=
  ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ((Matrix.of K).submatrix x x).PosSemidef

/-- The defining property of an almost everywhere positive semidefinite kernel, usable without
unfolding the predicate. -/
theorem isAEPSDKernel_iff {K : S → S → 𝕜} {μ : Measure S} :
    IsAEPSDKernel K μ ↔
      ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ((Matrix.of K).submatrix x x).PosSemidef :=
  (Iff.rfl)

variable [TopologicalSpace S]

/-- A kernel is a *spectral kernel* for `μ` if it has a spectral form on every bounded window, a
measurable set with compact closure. On the carrier of each window it is equal to its spectral
expansion, the diagonal included. -/
def IsSpectralKernel (K : S → S → 𝕜) (μ : Measure S) : Prop :=
  ∀ W : Set S, MeasurableSet W → IsCompact (closure W) → Nonempty (SpectralForm K μ W)

/-- The diagonal `x ↦ K x x` of a kernel has finite integral over every bounded window. -/
def IsLocallyIntegrableDiagonal (K : S → S → 𝕜) (μ : Measure S) : Prop :=
  ∀ W : Set S, MeasurableSet W → IsCompact (closure W) →
    ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ < ∞

variable {K : S → S → 𝕜} {μ : Measure S}

/-- The defining property of a spectral kernel, usable without unfolding the predicate. -/
theorem isSpectralKernel_iff :
    IsSpectralKernel K μ ↔
      ∀ W : Set S, MeasurableSet W → IsCompact (closure W) → Nonempty (SpectralForm K μ W) :=
  (Iff.rfl)

/-- The defining property of a locally integrable diagonal, usable without unfolding the
predicate. -/
theorem isLocallyIntegrableDiagonal_iff :
    IsLocallyIntegrableDiagonal K μ ↔
      ∀ W : Set S, MeasurableSet W → IsCompact (closure W) →
        ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ < ∞ :=
  (Iff.rfl)

/-- A spectral kernel has a locally integrable diagonal: its integral over a bounded window is
the sum of the eigenvalues of a spectral form there. -/
theorem IsSpectralKernel.isLocallyIntegrableDiagonal (hK : IsSpectralKernel K μ) :
    IsLocallyIntegrableDiagonal K μ := fun W hW hWc ↦
  (hK W hW hWc).some.lintegral_re_apply_self_lt_top hW

/-- **The kernel matrices of a spectral kernel are almost everywhere positive semidefinite.**
On a σ-compact space, almost every tuple lies in the carrier of a spectral form on one window
of an exhausting sequence, where its kernel matrix is positive semidefinite. -/
theorem IsSpectralKernel.isAEPSDKernel [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [SigmaFinite μ] (hK : IsSpectralKernel K μ) : IsAEPSDKernel K μ := by
  intro n
  let W : ℕ → Set S := fun m ↦ closure (compactCovering S m)
  have hWc : ∀ m, IsCompact (closure (W m)) := fun m ↦ by
    simpa [W, closure_closure] using (isCompact_compactCovering S m).closure
  let F : ∀ m, SpectralForm K μ (W m) := fun m ↦
    (hK (W m) isClosed_closure.measurableSet (hWc m)).some
  have hcarrier : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      ∀ m i, x i ∈ W m → x i ∈ (F m).carrier := by
    refine ae_all_iff.2 fun m ↦ ae_all_iff.2 fun i ↦ ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.pi_eval_preimage_null (μ := fun _ : Fin n ↦ μ) (i := i)
        (F m).measure_diff_carrier)] with x hx hxW
    by_contra h
    exact hx ⟨hxW, h⟩
  filter_upwards [hcarrier] with x hx
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, x i ∈ W m := by
    refine (eventually_all.2 fun i ↦ ?_).exists (f := atTop)
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.1 (iUnion_compactCovering S ▸ Set.mem_univ (x i))
    exact eventually_atTop.2 ⟨m₀, fun m hm ↦ subset_closure (compactCovering_subset S hm hm₀)⟩
  exact (F m).posSemidef_submatrix x fun i ↦ hx m i (hm i)

/-- The rank-one kernel `φ(x) conj (φ(y))` of a measurable `φ` that is square-integrable on every
bounded window is a spectral kernel. -/
theorem isSpectralKernel_mul_conj {φ : S → 𝕜} (hφm : Measurable φ)
    (hφ : ∀ W : Set S, MeasurableSet W → IsCompact (closure W) → MemLp φ 2 (μ.restrict W)) :
    IsSpectralKernel (fun x y ↦ φ x * conj (φ y)) μ := fun W hW hWc ↦
  nonempty_spectralForm_mul_conj hφm (hφ W hW hWc)

end TauCeti
