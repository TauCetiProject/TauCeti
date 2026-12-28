/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace

/-!
# The Mihlin–Hörmander multiplier theorem

Let `V` be a real inner product space of finite dimension `n ≥ 1` and `F` a complex Hilbert space.
A symbol `m : V → ℂ` of class `C^N` away from the origin satisfies **Mihlin's condition** of order
`N` with constant `A` if

`‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for every `k ≤ N` and every `ξ ≠ 0`.

The **Mihlin–Hörmander multiplier theorem**
(`TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`) says that if
`2N > n`, then for every `1 < p < ∞` the `L²` Fourier multiplier `T_m`
(`MeasureTheory.Lp.fourierMultiplierCLM`) is bounded in the `Lᵖ` norm, `‖T_m f‖_p ≤ C A ‖f‖_p`,
with `C` independent of `m` and `A`. Only the `N` derivatives that the condition controls are
assumed to exist, so `N = ⌊n / 2⌋ + 1` derivatives suffice, as in Hörmander's form of the theorem.
At `p = 1` the operator is of weak type `(1, 1)`, under the same hypothesis on `N` and with a
constant linear in `A`
(`TauCeti.exists_mul_volume_lt_enorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`).
The operator this defines on all of `Lᵖ`, and for a symbol of temperate growth the multiplier on
tempered distributions applied to `f ∈ Lᵖ`, are treated in
`TauCeti/Analysis/Fourier/MihlinHormander/Lp.lean`. The symbols of the Riesz transforms and of
`∂_v ∂_w Δ⁻¹`, and more generally every symbol that is smooth away from the origin and
homogeneous of degree `0`, satisfy Mihlin's condition of every order
(`TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq`).

## The argument

Cut `m` into the Littlewood–Paley pieces `ψⱼ • m` of a bump function supported in the ball of
radius `1 / 2`, which are `C^N` functions supported in `closedBall 0 (2 ^ j / 2)`. To make them
Schwartz functions, mollify the pieces with `-n < j ≤ n` by a normalized bump `ρₙ` of radius at
most `2⁻ⁿ` (`ContDiffBump.shrinking`), and let `σₙ = ∑_{-n < j ≤ n} ρₙ ⋆ (ψⱼ • m)` be the
mollified truncations. Since `ρₙ` is a nonnegative bump of mass `1`, the `σₙ` are bounded by
`‖m‖_∞` (`ContDiffBump.norm_normed_convolution_le`), and they converge to `m` away from the
origin (`ContDiffBump.convolution_tendsto_right`), because near each `ξ ≠ 0` the truncation agrees
with `m` for large `n`.

* The mollified pieces are supported in `closedBall 0 (2 ^ j)`, and since derivatives commute
  with the mollification (`ContDiffBump.iteratedFDeriv_normed_convolution`), they satisfy
  the derivative bounds `‖D^k (ρₙ ⋆ (ψⱼ • m)) ξ‖ ≤ C A / (2 ^ j) ^ k` for `k ≤ N` of the pieces
  themselves (`ContDiffBump.exists_norm_iteratedFDeriv_littlewoodPaley_smul_le`), with `C`
  independent of `j` and `n`. So the kernels `𝓕⁻ σₙ` satisfy Hörmander's condition
  `∫_{‖x‖ > 2 ‖h‖} ‖𝓕⁻ σₙ (x - h) - 𝓕⁻ σₙ x‖ dx ≤ B A` uniformly in `n`
  (`SchwartzMap.exists_setIntegral_norm_fourierInv_sum_sub_sub_le`).
* `T_{σₙ}` is convolution with `𝓕⁻ σₙ` (`SchwartzMap.coeFn_fourierMultiplierCLM_toLp`), and its
  adjoint is the multiplier with the mollified truncations of the conjugate symbol, which
  satisfies the same condition. The Calderón–Zygmund theorem under Hörmander's condition
  (`TauCeti.exists_eLpNorm_le_of_hormander`) then bounds `T_{σₙ}` in the `Lᵖ` norm uniformly
  in `n`.
* `T_{σₙ} f → T_m f` in `L²` (`MeasureTheory.Lp.tendsto_fourierMultiplierCLM_apply`), so almost
  everywhere along a subsequence, and Fatou's lemma passes the bound to `T_m`
  (`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto`).

The weak type bound follows the same steps, from the weak type bound under Hörmander's condition
(`TauCeti.exists_mul_volume_lt_enorm_le_of_hormander`) and the passage of weak type bounds to
limits of symbols (`MeasureTheory.Lp.mul_volume_lt_enorm_fourierMultiplierCLM_le_of_tendsto`).

The proof first treats symbols with Mihlin constant `1` and then rescales the symbol by `A⁻¹`. A
symbol satisfying Mihlin's condition with constant `A` is bounded by `A` away from the origin, so it
is essentially bounded (`TauCeti.memLp_top_of_norm_le`) and its multiplier has norm at most `A` on
`L²` (`TauCeti.norm_fourierMultiplierCLM_le_of_norm_le`).

On Schwartz functions the theorem reads `‖𝓕⁻ (m • 𝓕 φ)‖_p ≤ C A ‖φ‖_p`
(`SchwartzMap.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`). It extends to
symbols `b : V → G →L[ℂ] H` with values in operators between finite-dimensional complex normed
spaces (`TauCeti.exists_eLpNorm_fourierInv_apply_le_of_norm_iteratedFDeriv_le`), such as the
matrix-valued symbols of pseudodifferential operators on sections of vector bundles: in a basis of
`G →L[ℂ] H`, the coordinates of `b` are scalar symbols satisfying Mihlin's condition.

## References

* S. G. Mihlin, *On the multipliers of Fourier integrals*, Dokl. Akad. Nauk SSSR **109** (1956),
  701–703.
* L. Hörmander, *Estimates for translation invariant operators in Lᵖ spaces*, Acta Math. **104**
  (1960), 93–140.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 6.2.7.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV, §3.
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff LineDeriv Topology Convolution
open FourierTransform MeasureTheory Metric Filter ContinuousLinearMap Module

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

variable [FiniteDimensional ℝ V]

/-- The bump function equal to `1` on the ball of radius `1/4` and supported in the ball of radius
`1/2`, whose Littlewood–Paley cutoffs at scale `2 ^ j` are supported in
`closedBall 0 (2 ^ j / 2)`. -/
private def mihlinBump : ContDiffBump (0 : V) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The truncation `∑_{-n < j ≤ n} ψⱼ • m` of a symbol `m`. -/
private def mihlinCut (m : V → ℂ) (n : ℕ) (ξ : V) : ℂ :=
  ∑ j ∈ Finset.Ioc (-(n : ℤ)) n, mihlinBump.littlewoodPaley j ξ • m ξ

/-- The truncations are `(φ (2⁻ⁿ ξ) - φ (2ⁿ ξ)) • m ξ`, where `φ` is the bump function. -/
private theorem mihlinCut_apply (m : V → ℂ) (n : ℕ) (ξ : V) :
    mihlinCut m n ξ = (mihlinBump (V := V) (((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ) -
      mihlinBump (V := V) (((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)) • m ξ := by
  rw [mihlinCut, ← Finset.sum_smul, mihlinBump.sum_littlewoodPaley_Ioc (by omega)]

/-- The truncations of a symbol bounded by `A` away from the origin are bounded by `A`. -/
private theorem norm_mihlinCut_le {m : V → ℂ} {A : ℝ} (hmA : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) (hA : 0 ≤ A)
    (n : ℕ) (ξ : V) : ‖mihlinCut m n ξ‖ ≤ A := by
  rw [mihlinCut_apply]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hA]
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul ?_ (hmA ξ hξ) (norm_nonneg _) zero_le_one).trans (one_mul A).le
  have h₁ := (mihlinBump (V := V)).nonneg (x := ((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
  have h₂ := (mihlinBump (V := V)).le_one (x := ((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
  have h₃ := (mihlinBump (V := V)).nonneg (x := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
  have h₄ := (mihlinBump (V := V)).le_one (x := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Near a point `ξ₀ ≠ 0`, the truncations of large order agree with the symbol. -/
private theorem eventually_mihlinCut_eq (m : V → ℂ) {ξ₀ : V} (hξ₀ : ξ₀ ≠ 0) :
    ∀ᶠ p in atTop ×ˢ 𝓝 ξ₀, mihlinCut m p.1 p.2 = m p.2 := by
  obtain ⟨s, hs⟩ := (mihlinBump (V := V)).exists_finset_eventually_littlewoodPaley_eq_zero hξ₀
  filter_upwards [tendsto_fst.eventually
      ((Finset.tendsto_Ioc_neg (R := ℤ)).eventually_ge_atTop s),
    tendsto_snd.eventually (hs.and (eventually_ne_nhds hξ₀))] with p hn ⟨hξ, hξ0⟩
  have hsum : HasSum (fun j ↦ mihlinBump.littlewoodPaley j p.2)
      (∑ j ∈ Finset.Ioc (-(p.1 : ℤ)) p.1, mihlinBump.littlewoodPaley j p.2) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦ hξ j fun h ↦ hj (hn h)
  rw [mihlinCut, ← Finset.sum_smul, hsum.unique (mihlinBump.hasSum_littlewoodPaley hξ0),
    one_smul]

variable [MeasurableSpace V] [BorelSpace V]

/-- The mollifier of the `n`-th truncation: a normalized bump of radius `1 / (2 ^ n + 1)`. -/
private def mihlinMollifier (n : ℕ) : ContDiffBump (0 : V) :=
  ContDiffBump.shrinking one_pos (2 ^ n)

/-- The `j`-th piece `ψⱼ • m` of a symbol of class `C^N` away from the origin, mollified at scale
`1 / (2 ^ n + 1)`. It is smooth with compact support, hence a Schwartz function. -/
private def mihlinPiece {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ) (n : ℕ) (j : ℤ) :
    𝓢(V, ℂ) :=
  (((mihlinMollifier n).hasCompactSupport_normed (μ := volume)).convolution (lsmul ℝ ℝ)
    ((mihlinBump.hasCompactSupport_littlewoodPaley j).smul_right (f' := m))).toSchwartzMap
    ((mihlinMollifier n).contDiff_normed_convolution
      (mihlinBump.contDiff_littlewoodPaley_smul (n := N) hm j).continuous.locallyIntegrable)

/-- The mollified piece is the convolution of the bump `ρₙ` with `ψⱼ • m`. -/
private theorem coe_mihlinPiece {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ) (n : ℕ)
    (j : ℤ) :
    ⇑(mihlinPiece hm n j) =
      (mihlinMollifier n).normed volume ⋆[lsmul ℝ ℝ, volume]
        fun ξ ↦ mihlinBump.littlewoodPaley j ξ • m ξ :=
  (rfl)

/-- The pieces `ψⱼ • m` with `-n < j`, mollified at scale `1 / (2 ^ n + 1)`, are supported in
`closedBall 0 (2 ^ j)`. -/
private theorem support_mihlinPiece_subset {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ)
    {n : ℕ} {j : ℤ} (hj : -(n : ℤ) < j) :
    Function.support (mihlinPiece hm n j) ⊆ closedBall 0 (2 ^ j) := by
  refine (subset_tsupport _).trans ?_
  rw [coe_mihlinPiece]
  refine (ContDiffBump.tsupport_normed_convolution_subset _).trans ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hy' := ((tsupport_smul_subset_left _ _).trans
    (mihlinBump.tsupport_littlewoodPaley_subset j) hy).2
  have hx' : ‖x‖ ≤ 1 / ((2 ^ n : ℕ) + 1) := by
    simpa [mihlinMollifier] using mem_closedBall_zero_iff.1 hx
  -- The mollification radius is at most `2⁻ⁿ ≤ 2 ^ j / 2`.
  have hδ : 1 / (((2 ^ n : ℕ) : ℝ) + 1) ≤ 2 ^ j / 2 := by
    calc 1 / (((2 ^ n : ℕ) : ℝ) + 1) ≤ ((2 : ℝ) ^ n)⁻¹ := by
          rw [one_div]; push_cast; gcongr; linarith
      _ = 2 ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast]
      _ ≤ 2 ^ (j - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
      _ = 2 ^ j / 2 := zpow_sub_one₀ two_ne_zero j
  rw [mem_closedBall_zero_iff]
  calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ 2 ^ j / 2 + 2 ^ j * (1 / 2) := add_le_add (hx'.trans hδ) (by simpa [mihlinBump] using hy')
    _ = 2 ^ j := by ring

/-- The derivatives of order `k ≤ N` of the mollified pieces obey the bounds of the pieces. -/
private theorem norm_iteratedFDeriv_mihlinPiece_le {N : ℕ} {m : V → ℂ}
    (hm : ContDiffOn ℝ N m {0}ᶜ) {k : ℕ} (hk : k ≤ N) {j : ℤ} {B : ℝ}
    (hB : ∀ ξ, ‖iteratedFDeriv ℝ k (fun ξ ↦ mihlinBump.littlewoodPaley j ξ • m ξ) ξ‖ ≤ B)
    (n : ℕ) (ξ : V) : ‖iteratedFDeriv ℝ k (mihlinPiece hm n j) ξ‖ ≤ B := by
  rw [coe_mihlinPiece, (mihlinMollifier n).iteratedFDeriv_normed_convolution
    (mihlinBump.contDiff_littlewoodPaley_smul (n := N) hm j) (mod_cast hk)]
  exact (mihlinMollifier n).norm_normed_convolution_le (.of_forall hB) ξ

/-- The truncation `∑_{-n < j ≤ n} ψⱼ • m` of a symbol of class `C^N` away from the origin,
mollified at scale `1 / (2 ^ n + 1)`, as a Schwartz function. -/
private def mihlinTrunc {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ) (n : ℕ) : 𝓢(V, ℂ) :=
  ∑ j ∈ Finset.Ioc (-(n : ℤ)) n, mihlinPiece hm n j

/-- The mollified truncation is the mollification of the truncation. -/
private theorem mihlinTrunc_apply {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ) (n : ℕ)
    (ξ : V) :
    mihlinTrunc hm n ξ =
      ((mihlinMollifier n).normed volume ⋆[lsmul ℝ ℝ, volume] mihlinCut m n) ξ := by
  have hint (j : ℤ) := ((mihlinMollifier (V := V) n).hasCompactSupport_normed
    (μ := volume)).convolutionExists_left (lsmul ℝ ℝ) (mihlinMollifier n).continuous_normed
    ((mihlinBump.contDiff_littlewoodPaley_smul (n := N) hm j).continuous.locallyIntegrable
      (μ := volume)) ξ
  simp only [mihlinTrunc, sum_apply, coe_mihlinPiece, convolution_def, mihlinCut, map_sum]
  exact (integral_finsetSum _ fun j _ ↦ hint j).symm

/-- The mollified truncations of a symbol bounded by `A` away from the origin are bounded by
`A`. -/
private theorem norm_mihlinTrunc_le {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ) {A : ℝ}
    (hmA : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) (hA : 0 ≤ A) (n : ℕ) (ξ : V) : ‖mihlinTrunc hm n ξ‖ ≤ A := by
  rw [mihlinTrunc_apply]
  exact (mihlinMollifier n).norm_normed_convolution_le (.of_forall (norm_mihlinCut_le hmA hA n)) ξ

/-- Away from the origin the mollified truncations converge to the symbol. -/
private theorem tendsto_mihlinTrunc {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ) {ξ : V}
    (hξ : ξ ≠ 0) : Tendsto (fun n ↦ mihlinTrunc hm n ξ) atTop (𝓝 (m ξ)) := by
  simp only [mihlinTrunc_apply]
  have hmξ : ContinuousAt m ξ := hm.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hξ)
  refine ContDiffBump.convolution_tendsto_right (φ := mihlinMollifier) ?_
    (.of_forall fun n ↦ (continuous_finsetSum _ fun j _ ↦
      (mihlinBump.contDiff_littlewoodPaley_smul (n := N) hm j).continuous).aestronglyMeasurable)
    ((hmξ.tendsto.comp tendsto_snd).congr'
      ((eventually_mihlinCut_eq m hξ).mono fun _ h ↦ h.symm)) tendsto_const_nhds
  exact (ContDiffBump.tendsto_rOut_shrinking one_pos).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- Complex conjugation of the mollified truncation of a symbol is the mollified truncation of the
conjugate symbol. -/
private theorem conj_mihlinTrunc_apply {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ)
    (hm' : ContDiffOn ℝ N (fun ξ ↦ (starRingEnd ℂ) (m ξ)) {0}ᶜ) (n : ℕ) (ξ : V) :
    (starRingEnd ℂ) (mihlinTrunc hm n ξ) = mihlinTrunc hm' n ξ := by
  simp only [mihlinTrunc_apply, convolution_def, ← integral_conj, mihlinCut]
  simp [Complex.real_smul]

/-- **Hörmander's condition for the truncations**, uniformly in the truncation and in the symbol:
the kernels `𝓕⁻ σₙ` of the mollified truncations `σₙ` of a symbol satisfying Mihlin's condition
of order `N > n / 2` with constant `1` satisfy `∫_{‖x‖ > 2 ‖h‖} ‖𝓕⁻ σₙ (x - h) - 𝓕⁻ σₙ x‖ dx ≤ B`.
-/
private theorem exists_setIntegral_norm_fourierInv_mihlinTrunc_sub_sub_le {N : ℕ}
    (hN : finrank ℝ V < 2 * N) :
    ∃ B, 0 ≤ B ∧ ∀ {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ),
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ 1 / ‖ξ‖ ^ k) → ∀ (n : ℕ) (h : V),
        ∫ x in {x | 2 * ‖h‖ < ‖x‖},
          ‖𝓕⁻ (mihlinTrunc hm n) (x - h) - 𝓕⁻ (mihlinTrunc hm n) x‖ ≤ B := by
  obtain ⟨C₀, hC₀, hpiece⟩ :=
    (mihlinBump (V := V)).exists_norm_iteratedFDeriv_littlewoodPaley_smul_le N
  obtain ⟨C, hC, hK⟩ :=
    SchwartzMap.exists_setIntegral_norm_fourierInv_sum_sub_sub_le (H := ℂ)
      (stdOrthonormalBasis ℝ V) hN
  refine ⟨C * C₀, mul_nonneg hC hC₀, fun hm hmA n h ↦ ?_⟩
  refine hK (fun j ↦ mihlinPiece hm n j) _ hC₀
    (fun j hj ↦ support_mihlinPiece_subset hm (Finset.mem_Ioc.1 hj).1) (fun j _ k hk i ξ ↦ ?_) h
  rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  refine ((iteratedFDeriv ℝ k (mihlinPiece hm n j : V → ℂ) ξ).le_opNorm _).trans ?_
  simpa using norm_iteratedFDeriv_mihlinPiece_le hm hk
    (fun η ↦ hpiece hm zero_le_one hmA j k hk η) n ξ

/-- The real-linear kernel `k x y = 𝓕⁻ σ (x - y) • id` of the multiplier with symbol `σ`. -/
private def mihlinKernel (σ : 𝓢(V, ℂ)) (x y : V) : F →L[ℝ] F :=
  lsmul ℝ ℂ (𝓕⁻ σ (x - y))

/-- The kernel `mihlinKernel σ` is continuous, hence strongly measurable. -/
private theorem stronglyMeasurable_mihlinKernel (σ : 𝓢(V, ℂ)) :
    StronglyMeasurable (Function.uncurry (mihlinKernel (F := F) σ)) :=
  ((lsmul ℝ ℂ).continuous.comp ((𝓕⁻ σ).continuous.comp continuous_sub)).stronglyMeasurable

/-- The differences of `mihlinKernel σ` are dominated by those of `𝓕⁻ σ`. -/
private theorem norm_mihlinKernel_sub_le (σ : 𝓢(V, ℂ)) (x y y' : V) :
    ‖mihlinKernel (F := F) σ x y - mihlinKernel σ x y'‖ ≤ ‖𝓕⁻ σ (x - y) - 𝓕⁻ σ (x - y')‖ := by
  rw [mihlinKernel, mihlinKernel, ← map_sub]
  exact opNorm_lsmul_apply_le _

variable [CompleteSpace F]

/-- The `L²` multiplier with a Schwartz symbol `σ`, viewed as a real-linear operator, is given by
the kernel `mihlinKernel σ`. -/
private theorem ae_fourierMultiplierCLM_eq_integral_mihlinKernel (σ : 𝓢(V, ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    ∀ᵐ x, (Lp.fourierMultiplierCLM F (σ.toLp ∞)).restrictScalars ℝ f x =
      ∫ z, mihlinKernel σ x z (f z) := by
  filter_upwards [σ.coeFn_fourierMultiplierCLM_toLp f] with x hx
  simp [hx, mihlinKernel]

/-- The truncations of a symbol bounded by `1` give multipliers of norm at most `1`. -/
private theorem norm_toLp_mihlinTrunc_le {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ)
    (hmA : ∀ ξ ≠ 0, ‖m ξ‖ ≤ 1) (n : ℕ) : ‖(mihlinTrunc hm n).toLp ∞ (volume : Measure V)‖ ≤ 1 :=
  SchwartzMap.norm_toLp_top_le.trans (SchwartzMap.seminorm_le_bound ℝ 0 0 _ zero_le_one fun ξ ↦ by
    simpa using norm_mihlinTrunc_le hm hmA zero_le_one n ξ)

/-- The truncations of a symbol bounded by `1` give real-linear multipliers of norm at most `1`. -/
private theorem enorm_restrictScalars_fourierMultiplierCLM_mihlinTrunc_le {N : ℕ} {m : V → ℂ}
    (hm : ContDiffOn ℝ N m {0}ᶜ) (hmA : ∀ ξ ≠ 0, ‖m ξ‖ ≤ 1) (n : ℕ) :
    ‖(Lp.fourierMultiplierCLM F ((mihlinTrunc hm n).toLp ∞ (volume : Measure V))).restrictScalars
      ℝ‖ₑ ≤ 1 := by
  rw [← ofReal_norm, norm_restrictScalars, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    ((Lp.norm_fourierMultiplierCLM_le _).trans (norm_toLp_mihlinTrunc_le hm hmA n))

/-- The truncated symbols converge almost everywhere to the symbol. -/
private theorem ae_tendsto_toLp_mihlinTrunc [Nontrivial V] {N : ℕ} {m : V → ℂ}
    (hm : ContDiffOn ℝ N m {0}ᶜ) {m' : Lp ℂ ∞ (volume : Measure V)} (hm' : m' =ᵐ[volume] m) :
    ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ (mihlinTrunc hm n).toLp ∞ (volume : Measure V) ξ) atTop
      (𝓝 (m' ξ)) := by
  filter_upwards [ae_all_iff.2 fun n ↦ (mihlinTrunc hm n).coeFn_toLp ENNReal.top_ne_zero
      (volume : Measure V), hm', Measure.ae_ne volume 0] with ξ h₁ h₂ h₃
  simp only [h₁, h₂]
  exact tendsto_mihlinTrunc hm h₃

/-- Complex conjugation of the truncated symbol truncates the conjugate symbol. -/
private theorem star_toLp_mihlinTrunc {N : ℕ} {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ)
    (hm' : ContDiffOn ℝ N (fun ξ ↦ (starRingEnd ℂ) (m ξ)) {0}ᶜ) (n : ℕ) :
    star ((mihlinTrunc hm n).toLp ∞ (volume : Measure V)) =
      (mihlinTrunc hm' n).toLp ∞ (volume : Measure V) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((mihlinTrunc hm n).toLp ∞ (volume : Measure V)),
    (mihlinTrunc hm n).coeFn_toLp ENNReal.top_ne_zero (volume : Measure V),
    (mihlinTrunc hm' n).coeFn_toLp ENNReal.top_ne_zero (volume : Measure V)] with ξ h₁ h₂ h₃
  rw [h₁, Pi.star_apply, h₂, h₃, Complex.star_def, conj_mihlinTrunc_apply hm hm']

/-- **The Calderón–Zygmund bound for the truncations**, uniformly in the truncation and in the
symbol, for symbols satisfying Mihlin's condition of order `N > n / 2` with constant `1`. -/
private theorem exists_eLpNorm_fourierMultiplierCLM_mihlinTrunc_le {N : ℕ}
    (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ),
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ 1 / ‖ξ‖ ^ k) →
      ∀ (n : ℕ) (f : Lp F 2 (volume : Measure V)),
        eLpNorm (Lp.fourierMultiplierCLM F ((mihlinTrunc hm n).toLp ∞ volume) f) p volume ≤
          C * eLpNorm f p volume := by
  -- The Calderón–Zygmund theorem is stated for real Hilbert spaces.
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨B, -, hB⟩ := exists_setIntegral_norm_fourierInv_mihlinTrunc_sub_sub_le (V := V) hN
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_hormander (V := V) (H := F) (K := F) (M := 1)
    (B := ENNReal.ofReal B) (B' := ENNReal.ofReal B) ENNReal.one_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hp hp_top
  refine ⟨C, fun {m} hm hmA n f ↦ ?_⟩
  have hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ 1 := fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le _) ξ hξ
  set σ := mihlinTrunc hm n
  -- The conjugate symbol is of class `C^N` away from the origin and satisfies the same Mihlin
  -- bounds.
  have hm' : ContDiffOn ℝ N (fun ξ ↦ (starRingEnd ℂ) (m ξ)) {0}ᶜ :=
    Complex.conjCLE.contDiff.comp_contDiffOn hm
  have hmA' : ∀ k ≤ N, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ k (fun ξ ↦ (starRingEnd ℂ) (m ξ)) ξ‖ ≤ 1 / ‖ξ‖ ^ k := fun k hk ξ hξ ↦ by
    simpa [Function.comp_def, Complex.conjLIE_apply] using
      (Complex.conjLIE.norm_iteratedFDeriv_comp_left m ξ k).trans_le (hmA k hk ξ hξ)
  set σ' := mihlinTrunc hm' n
  set T := (Lp.fourierMultiplierCLM F (σ.toLp ∞ (volume : Measure V))).restrictScalars ℝ
  have hT : adjoint T =
      (Lp.fourierMultiplierCLM F (σ'.toLp ∞ (volume : Measure V))).restrictScalars ℝ := by
    rw [L2.adjoint_restrictScalars, Lp.adjoint_fourierMultiplierCLM,
      star_toLp_mihlinTrunc hm hm']
  have hTn : ‖T‖ₑ ≤ 1 := enorm_restrictScalars_fourierMultiplierCLM_mihlinTrunc_le hm hm0 n
  refine hC T (mihlinKernel σ) (mihlinKernel σ') hTn (stronglyMeasurable_mihlinKernel σ)
    (stronglyMeasurable_mihlinKernel σ') (setLIntegral_enorm_sub_le_of_norm_sub_le (𝓕⁻ σ).integrable
      (norm_mihlinKernel_sub_le σ) (hB hm hmA n))
    (setLIntegral_enorm_sub_le_of_norm_sub_le (𝓕⁻ σ').integrable
      (norm_mihlinKernel_sub_le σ') (hB hm' hmA' n))
    (fun g _ _ _ ↦ (ae_fourierMultiplierCLM_eq_integral_mihlinKernel σ g).mono fun _ hx _ ↦ hx)
    (fun g _ _ _ ↦ hT ▸ (ae_fourierMultiplierCLM_eq_integral_mihlinKernel σ' g).mono
      fun _ hx _ ↦ hx) f

/-- **The weak type `(1, 1)` bound for the truncations**, uniformly in the truncation and in the
symbol, for symbols satisfying Mihlin's condition of order `N > n / 2` with constant `1`. -/
private theorem exists_mul_volume_lt_enorm_fourierMultiplierCLM_mihlinTrunc_le {N : ℕ}
    (hN : finrank ℝ V < 2 * N) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ),
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ 1 / ‖ξ‖ ^ k) →
      ∀ (n : ℕ) (f : Lp F 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖Lp.fourierMultiplierCLM F ((mihlinTrunc hm n).toLp ∞ volume) f x‖ₑ} ≤
          C * eLpNorm f 1 volume := by
  -- The Calderón–Zygmund theorem is stated for real Hilbert spaces.
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨B, -, hB⟩ := exists_setIntegral_norm_fourierInv_mihlinTrunc_sub_sub_le (V := V) hN
  obtain ⟨C, hC⟩ := exists_mul_volume_lt_enorm_le_of_hormander (V := V) (E := F) (F := F) (M := 1)
    (B := ENNReal.ofReal B) ENNReal.one_ne_top ENNReal.ofReal_ne_top
  refine ⟨C, fun {m} hm hmA n f t ↦ ?_⟩
  have hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ 1 := fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le _) ξ hξ
  set σ := mihlinTrunc hm n
  set T := (Lp.fourierMultiplierCLM F (σ.toLp ∞ (volume : Measure V))).restrictScalars ℝ
  have hTn : ‖T‖ₑ ≤ 1 := enorm_restrictScalars_fourierMultiplierCLM_mihlinTrunc_le hm hm0 n
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  exact hC T (mihlinKernel σ) hTn (stronglyMeasurable_mihlinKernel σ)
    (setLIntegral_enorm_sub_le_of_norm_sub_le (𝓕⁻ σ).integrable (norm_mihlinKernel_sub_le σ)
      (hB hm hmA n))
    (fun g _ _ _ ↦ (ae_fourierMultiplierCLM_eq_integral_mihlinKernel σ g).mono fun _ hx _ ↦ hx) f t

/-- The Mihlin–Hörmander bound for symbols with Mihlin constant `1`: the truncated bounds pass to
the limit, since the truncated multipliers converge strongly on `L²`. -/
private theorem exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le_one
    [Nontrivial V] {N : ℕ} (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ N m {0}ᶜ →
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ 1 / ‖ξ‖ ^ k) →
      ∀ m' : Lp ℂ ∞ (volume : Measure V), m' =ᵐ[volume] m →
      ∀ f : Lp F 2 (volume : Measure V),
        eLpNorm (Lp.fourierMultiplierCLM F m' f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fourierMultiplierCLM_mihlinTrunc_le (F := F) hN hp hp_top
  refine ⟨C, fun {m} hm hmA m' hm' f ↦ ?_⟩
  have hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ 1 := fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le _) ξ hξ
  refine Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto (B := 1)
    (.of_forall (norm_toLp_mihlinTrunc_le hm hm0)) (ae_tendsto_toLp_mihlinTrunc hm hm') f
    fun n ↦ hC hm hmA n f

/-- A symbol continuous and bounded by `A` away from the origin is essentially bounded, by `A`.
For a symbol satisfying Mihlin's condition with constant `A`, this provides the element of `L^∞`
almost everywhere equal to the symbol that the theorems on Mihlin multipliers quantify over. -/
theorem memLp_top_of_norm_le {m : V → ℂ} (hm : ContinuousOn m {0}ᶜ) {A : ℝ}
    (hA : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) : MemLp m ∞ (volume : Measure V) := by
  have hmeas : AEStronglyMeasurable m (volume : Measure V) :=
    (measurable_of_continuousOn_compl_singleton 0 hm).aestronglyMeasurable
  -- On the zero space `m` is constant.
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact memLp_top_of_bound hmeas ‖m 0‖ (.of_forall fun ξ ↦ by rw [Subsingleton.elim ξ 0])
  refine memLp_top_of_bound hmeas A ?_
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  exact hA ξ hξ

/-- The norm of a multiplier on `L²` is at most a bound for its symbol away from the origin, such as
the Mihlin constant of the symbol. -/
theorem norm_fourierMultiplierCLM_le_of_norm_le [Nontrivial V] {m : V → ℂ} {A : ℝ}
    (hA : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) {m' : Lp ℂ ∞ (volume : Measure V)} (hm' : m' =ᵐ[volume] m) :
    ‖Lp.fourierMultiplierCLM F m'‖ ≤ A := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : V)
  refine (Lp.norm_fourierMultiplierCLM_le _).trans
    (Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (hA ξ₀ hξ₀)) ?_)
  filter_upwards [hm', Measure.ae_ne volume 0] with ξ h hξ
  rw [h]
  exact hA ξ hξ

/-- **Rescaling the symbol.** A multiplier whose symbol satisfies Mihlin's condition with
constant `A` is `A` times a multiplier whose symbol satisfies the condition with constant `1`. -/
private theorem exists_fourierMultiplierCLM_eq_smul_of_norm_iteratedFDeriv_le [Nontrivial V]
    {N : ℕ} {m : V → ℂ}
    (hm : ContDiffOn ℝ N m {0}ᶜ) {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    {m' : Lp ℂ ∞ (volume : Measure V)} (hm' : m' =ᵐ[volume] m) :
    ∃ (m₁ : V → ℂ) (m₁' : Lp ℂ ∞ (volume : Measure V)), ContDiffOn ℝ N m₁ {0}ᶜ ∧
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m₁ ξ‖ ≤ 1 / ‖ξ‖ ^ k) ∧ m₁' =ᵐ[volume] m₁ ∧
      ∀ f : Lp F 2 (volume : Measure V),
        Lp.fourierMultiplierCLM F m' f = (A : ℂ) • Lp.fourierMultiplierCLM F m₁' f := by
  set c : ℂ := (((A : ℝ)⁻¹ : ℝ) : ℂ)
  -- For `A = 0` the symbol vanishes away from the origin, hence almost everywhere.
  have hAc : (A : ℂ) • c • m' = m' := by
    rcases eq_or_ne A 0 with rfl | hA
    · refine (Lp.ext ?_ : _ = m')
      rw [NNReal.coe_zero, Complex.ofReal_zero, zero_smul]
      filter_upwards [hm', Lp.coeFn_zero ℂ ∞ (volume : Measure V), Measure.ae_ne volume 0]
        with ξ h₁ h₂ h₃
      rw [h₁, h₂, Pi.zero_apply, eq_comm, ← norm_le_zero_iff]
      simpa using hmA 0 (Nat.zero_le _) ξ h₃
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA),
        Complex.ofReal_one, one_smul]
  refine ⟨fun ξ ↦ c • m ξ, c • m', hm.const_smul c, fun k hk ξ hξ ↦ ?_, ?_, fun f ↦ ?_⟩
  · rw [iteratedFDeriv_const_smul_apply'
      ((hm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)).of_le (mod_cast hk)), norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 A.coe_nonneg)]
    calc (A : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k m ξ‖ ≤ (A : ℝ)⁻¹ * (A / ‖ξ‖ ^ k) := by
          gcongr
          exact hmA k hk ξ hξ
      _ = (A : ℝ)⁻¹ * A / ‖ξ‖ ^ k := by rw [mul_div_assoc]
      _ ≤ 1 / ‖ξ‖ ^ k := by
          gcongr
          exact inv_mul_le_one
  · filter_upwards [Lp.coeFn_smul c m', hm'] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply, h₂]
  · rw [← smul_apply, ← Lp.fourierMultiplierCLM_smul, hAc]

/-- **The Mihlin–Hörmander multiplier theorem.** Let `V` be a real inner product space of finite
dimension `n ≥ 1`, let `N` be an integer with `2N > n`, and let `1 < p < ∞`. There is a constant
`C` with the following property. Let `m : V → ℂ` be of class `C^N` away from the origin and
satisfy **Mihlin's condition** of order `N` with constant `A`:

`‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for every `k ≤ N` and every `ξ ≠ 0`.

Then the `L²` Fourier multiplier `T_m` with symbol `m` is bounded in the `Lᵖ` norm:
`‖T_m f‖_p ≤ C A ‖f‖_p` for every `f ∈ L²(V, F)`, with values in any complex Hilbert space `F`.
The symbol enters as any element of `L^∞` almost everywhere equal to `m`, and the constant `C`
does not depend on `m` or `A`. -/
theorem exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le [Nontrivial V] {N : ℕ}
    (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ m' : Lp ℂ ∞ (volume : Measure V), m' =ᵐ[volume] m →
      ∀ f : Lp F 2 (volume : Measure V),
        eLpNorm (Lp.fourierMultiplierCLM F m' f) p volume ≤ C * A * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le_one (F := F) hN hp hp_top
  refine ⟨C, fun {m} hm {A} hmA m' hm' f ↦ ?_⟩
  obtain ⟨m₁, m₁', hm₁, hmA₁, hm₁', hT⟩ :=
    exists_fourierMultiplierCLM_eq_smul_of_norm_iteratedFDeriv_le (F := F) hm hmA hm'
  rw [hT, eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, mul_comm (C : ℝ≥0∞),
    mul_assoc]
  gcongr
  · simp [← ofReal_norm]
  · exact hC hm₁ hmA₁ m₁' hm₁' f

/-- **The weak type `(1, 1)` endpoint of the Mihlin–Hörmander theorem.** Let `V` be a real inner
product space of finite dimension `n ≥ 1` and let `2N > n`. There is a constant `C` such that for
every `m : V → ℂ` of class `C^N` away from the origin satisfying Mihlin's condition of order `N`
with constant `A`, the `L²` Fourier multiplier `T_m` satisfies

`t * |{x | t < ‖T_m f x‖}| ≤ C A ‖f‖₁` for every `f ∈ L²(V, F)` and every `t`.

This replaces the `Lᵖ` bound
(`TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`) at `p = 1`, where
the latter fails already for the Riesz transforms. -/
theorem exists_mul_volume_lt_enorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    [Nontrivial V] {N : ℕ} (hN : finrank ℝ V < 2 * N) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ m' : Lp ℂ ∞ (volume : Measure V), m' =ᵐ[volume] m →
      ∀ (f : Lp F 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖Lp.fourierMultiplierCLM F m' f x‖ₑ} ≤
          C * A * eLpNorm f 1 volume := by
  obtain ⟨C, hC⟩ :=
    exists_mul_volume_lt_enorm_fourierMultiplierCLM_mihlinTrunc_le (V := V) (F := F) hN
  refine ⟨C, fun {m} hm {A} hmA m' hm' f t ↦ ?_⟩
  obtain ⟨m₁, m₁', hm₁, hmA₁, hm₁', hT⟩ :=
    exists_fourierMultiplierCLM_eq_smul_of_norm_iteratedFDeriv_le (F := F) hm hmA hm'
  have hae := Lp.coeFn_smul (A : ℂ) (Lp.fourierMultiplierCLM F m₁' f)
  have hAe : ‖(A : ℂ)‖ₑ = A := by simp [← ofReal_norm]
  have hset : volume {x | t < ‖Lp.fourierMultiplierCLM F m' f x‖ₑ} =
      volume {x | t < A * ‖Lp.fourierMultiplierCLM F m₁' f x‖ₑ} := by
    refine measure_congr (hae.mono fun x hx ↦ ?_)
    simp only [Set.mem_ofPred_eq, hT, hx, Pi.smul_apply, eNorm_smul, hAe]
  rw [hset]
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  have hA0 : (A : ℝ≥0∞) ≠ 0 := by simpa using hA
  -- The bound for the rescaled symbol, at the height `t / A`.
  have hm0 : ∀ ξ ≠ 0, ‖m₁ ξ‖ ≤ 1 := fun ξ hξ ↦ by simpa using hmA₁ 0 (Nat.zero_le _) ξ hξ
  have key : t / A * volume {x | t / A < ‖Lp.fourierMultiplierCLM F m₁' f x‖ₑ} ≤
      C * eLpNorm f 1 volume := by
    exact Lp.mul_volume_lt_enorm_fourierMultiplierCLM_le_of_tendsto (B := 1)
      (.of_forall (norm_toLp_mihlinTrunc_le hm₁ hm0)) (ae_tendsto_toLp_mihlinTrunc hm₁ hm₁') f
      (.of_forall fun n ↦ hC hm₁ hmA₁ n f _)
  simp only [ENNReal.div_lt_iff (.inl hA0) (.inl ENNReal.coe_ne_top), mul_comm _ (A : ℝ≥0∞)]
    at key
  calc t * volume {x | t < A * ‖Lp.fourierMultiplierCLM F m₁' f x‖ₑ}
      = A * (t / A * volume {x | t < A * ‖Lp.fourierMultiplierCLM F m₁' f x‖ₑ}) := by
        rw [← mul_assoc, ENNReal.mul_div_cancel hA0 ENNReal.coe_ne_top]
    _ ≤ A * (C * eLpNorm f 1 volume) := by gcongr
    _ = C * A * eLpNorm f 1 volume := by ring

/-- **The Mihlin–Hörmander multiplier theorem on Schwartz functions.** Let `V` be a real inner
product space of finite dimension `n ≥ 1`, let `2N > n` and `1 < p < ∞`. There is a constant `C`
such that for every symbol `m` of temperate growth satisfying Mihlin's condition of order `N`
with constant `A`, the Fourier multiplier `𝓕⁻ (m • 𝓕 φ)` of every Schwartz function `φ` with
values in a complex Hilbert space satisfies `‖𝓕⁻ (m • 𝓕 φ)‖_p ≤ C A ‖φ‖_p`. -/
theorem _root_.SchwartzMap.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    [Nontrivial V] {N : ℕ} (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, m.HasTemperateGrowth → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ φ : 𝓢(V, F), eLpNorm (SchwartzMap.fourierMultiplierCLM F m φ) p volume ≤
        C * A * eLpNorm φ p volume := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le (F := F) hN hp hp_top
  refine ⟨C, fun {m} hm {A} hmA φ ↦ ?_⟩
  -- The symbol is bounded, by Mihlin's condition of order zero away from the origin, and on
  -- Schwartz functions the multiplier agrees with the `L²` multiplier.
  have hm_bdd : MemLp m (∞ : ℝ≥0∞) volume := memLp_top_of_norm_le hm.1.continuous.continuousOn
    fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le _) ξ hξ
  have h := hC (hm.1.of_le (mod_cast le_top)).contDiffOn hmA (hm_bdd.toLp m) hm_bdd.coeFn_toLp
    (φ.toLp 2)
  rwa [SchwartzMap.toLp_fourierMultiplierCLM_eq hm hm_bdd,
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero _),
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero _)] at h

/-- **The Mihlin–Hörmander theorem for operator-valued symbols.** Let `V` be a real inner product
space of finite dimension `n ≥ 1`, let `2N > n` and `1 < p < ∞`, and let `G` and `H` be
finite-dimensional complex normed spaces. There is a constant `C` such that for every symbol
`b : V → G →L[ℂ] H` of temperate growth satisfying Mihlin's condition of order `N` with constant
`A`, the Fourier multiplier `𝓕⁻ (ξ ↦ b ξ (𝓕 u ξ))` of every Schwartz function `u` satisfies
`‖𝓕⁻ (b 𝓕 u)‖_p ≤ C A ‖u‖_p`.

The norms of `G` and `H` need not come from inner products. The symbol is expanded as
`b ξ = ∑ₖ mₖ(ξ) Bₖ` in a basis `Bₖ` of `G →L[ℂ] H`, whose coordinate functionals turn Mihlin's
condition for `b` into Mihlin's condition for the scalar symbols `mₖ`, and `H` is identified with
a Euclidean space. -/
theorem exists_eLpNorm_fourierInv_apply_le_of_norm_iteratedFDeriv_le {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G] [NormedAddCommGroup H]
    [NormedSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial V] {N : ℕ} (hN : finrank ℝ V < 2 * N)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {b : V → G →L[ℂ] H}, b.HasTemperateGrowth → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k b ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ u : 𝓢(V, G), eLpNorm (𝓕⁻ fun ξ ↦ b ξ (𝓕 u ξ)) p volume ≤
        C * A * eLpNorm u p volume := by
  classical
  have := FiniteDimensional.completeSpace ℂ G
  have := FiniteDimensional.completeSpace ℂ H
  set B := Module.finBasis ℂ (G →L[ℂ] H)
  set E := EuclideanSpace ℂ (Fin (finrank ℂ H))
  let e : H ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let c : Fin (finrank ℂ (G →L[ℂ] H)) → (G →L[ℂ] H) →L[ℂ] ℂ :=
    fun k ↦ LinearMap.toContinuousLinearMap (B.coord k)
  obtain ⟨C₀, hC₀⟩ :=
    SchwartzMap.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le (F := E) hN hp
      hp_top
  refine ⟨∑ k, C₀ * (‖(e.symm : E →L[ℂ] H)‖₊ * ‖c k‖₊ * ‖(e : H →L[ℂ] E).comp (B k)‖₊),
    fun {b} hb {A} hA u ↦ ?_⟩
  -- The scalar coefficients `mₖ = cₖ ∘ b` satisfy Mihlin's condition with constant `‖cₖ‖ A`.
  set m : Fin (finrank ℂ (G →L[ℂ] H)) → V → ℂ := fun k ξ ↦ c k (b ξ)
  have hm (k) : (m k).HasTemperateGrowth :=
    hb.continuousLinearMap_comp (c k)
  have hmA (k) : ∀ j ≤ N, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ j (m k) ξ‖ ≤ ((‖c k‖₊ * A : ℝ≥0) : ℝ) / ‖ξ‖ ^ j := by
    intro j hj ξ hξ
    have h := ((c k).restrictScalars ℝ).norm_iteratedFDeriv_comp_left (hb.1.contDiffAt (x := ξ))
      (n := j) (by exact_mod_cast le_top)
    rw [ContinuousLinearMap.norm_restrictScalars] at h
    refine h.trans ?_
    rw [NNReal.coe_mul, coe_nnNorm, mul_div_assoc]
    gcongr
    exact hA j hj ξ hξ
  -- The multiplier of `b` is the sum of the scalar multipliers `mₖ(D)` applied to `e ∘ Bₖ ∘ u`.
  set uk : Fin (finrank ℂ (G →L[ℂ] H)) → 𝓢(V, E) :=
    fun k ↦ SchwartzMap.postcompCLM ((e : H →L[ℂ] E).comp (B k)) u
  have hdec : (𝓕⁻ fun ξ ↦ b ξ (𝓕 u ξ)) =
      ∑ k, fun x ↦ (e.symm : E →L[ℂ] H) (SchwartzMap.fourierMultiplierCLM E (m k) (uk k) x) := by
    set Φ : 𝓢(V, H) := ∑ k, SchwartzMap.postcompCLM (e.symm : E →L[ℂ] H)
      (SchwartzMap.smulLeftCLM E (m k) (𝓕 (uk k)))
    have hΦ : (fun ξ ↦ b ξ (𝓕 u ξ)) = ⇑Φ := by
      funext ξ
      simp only [Φ, sum_apply, SchwartzMap.postcompCLM_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hm _)]
      simp only [uk, SchwartzMap.fourier_postcompCLM_apply, map_smul, comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, m, c,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
      conv_lhs => rw [← B.sum_repr (b ξ)]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    funext x
    rw [hΦ, ← SchwartzMap.fourierInv_coe, fourierInv_sum, sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SchwartzMap.fourierInv_postcompCLM_apply, SchwartzMap.fourierMultiplierCLM_apply]
  rw [hdec]
  refine (eLpNorm_sum_le (by exact_mod_cast hp.le)).trans ?_
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h₁ : eLpNorm (fun x ↦ (e.symm : E →L[ℂ] H)
      (SchwartzMap.fourierMultiplierCLM E (m k) (uk k) x)) p volume ≤
      ‖(e.symm : E →L[ℂ] H)‖₊ *
        eLpNorm (SchwartzMap.fourierMultiplierCLM E (m k) (uk k)) p volume :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((e.symm : E →L[ℂ] H).continuous.comp (SchwartzMap.continuous _)).aestronglyMeasurable
      (.of_forall fun x ↦ (e.symm : E →L[ℂ] H).le_opNNNorm _) p
  have h₂ : eLpNorm (uk k) p volume ≤ ‖(e : H →L[ℂ] E).comp (B k)‖₊ * eLpNorm u p volume :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (SchwartzMap.continuous _).aestronglyMeasurable
      (.of_forall fun x ↦ by
        simpa [uk] using ((e : H →L[ℂ] E).comp (B k)).le_opNNNorm (u x)) p
  calc _ ≤ ‖(e.symm : E →L[ℂ] H)‖₊ * (C₀ * ((‖c k‖₊ * A : ℝ≥0) : ℝ≥0∞) *
        (‖(e : H →L[ℂ] E).comp (B k)‖₊ * eLpNorm u p volume)) := by
        refine h₁.trans ?_
        gcongr
        exact (hC₀ (hm k) (hmA k) (uk k)).trans (by gcongr)
    _ = _ := by push_cast; ring

end TauCeti
