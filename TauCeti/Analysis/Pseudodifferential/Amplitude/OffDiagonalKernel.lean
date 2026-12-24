/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Expansion
public import TauCeti.Analysis.Pseudodifferential.OffDiagonalKernel
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# The kernel of the quantization of an amplitude off the diagonal

The quantization of an amplitude `a(x, y, ξ)` of order `m` on `ℝⁿ`,

`Op(a) u (x) = (2π)⁻ⁿ ∫∫ exp(i ⟪x - y, ξ⟫) a(x, y, ξ) u(y) dy dξ`,

has the Schwartz kernel `K_a(x, y) = (2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) a(x, y, ξ) dξ`. At a fixed input
position `y` this is the kernel at `(x, y)` of the left quantization of the symbol
`(x, ξ) ↦ a(x, y, ξ)` (`TauCeti.Amplitude.freezeInput`), so off the diagonal it is the function
obtained by repeated integration by parts in `ξ` in
`TauCeti.Analysis.Pseudodifferential.OffDiagonalKernel`. This defines
`TauCeti.Amplitude.offDiagonalKernel`.

That this kernel represents the operator, and that it is smooth, is deduced from the reduction of
amplitudes to left symbols. If `a` has proper input support, its kernel is the kernel of its left
symbol (`TauCeti.Amplitude.offDiagonalKernel_leftSymbol`). For orders `m < -n` this is Fubini's
theorem and Fourier inversion in `y`. Since `∂_{ξ_j}` multiplies both kernels by `-i(x - y)_j` and
lowers the order by one, it follows for all orders. A general amplitude agrees, for input positions
near a given compact set, with one of proper input support.

If `φ(x, y)` is smooth and equal to `1` near the diagonal, then `Op(a)` is the sum of `Op(φ a)` and
of the integral operator with kernel `(1 - φ(x, y)) K_a(x, y)`, which is smooth on all of
`ℝⁿ × ℝⁿ`. Taking `φ` supported near the diagonal writes the quantization of an arbitrary
amplitude, with no support condition, as a properly supported left quantization plus an operator
with smooth kernel.

## Main declarations

* `TauCeti.Amplitude.freezeInput a y`: the symbol `(x, ξ) ↦ a(x, y, ξ)`.
* `TauCeti.Amplitude.offDiagonalKernel a`: the kernel `K_a(x, y)` for `x ≠ y`.
* `TauCeti.Amplitude.offDiagonalKernel_leftSymbol`: it is the kernel of the left symbol.
* `TauCeti.Amplitude.contDiffOn_offDiagonalKernel`: it is smooth off the diagonal.
* `TauCeti.Amplitude.quantizeAmplitudeValue_eq_integral_offDiagonalKernel`: **kernel
  representation**, `Op(a) u (x) = ∫ K_a(x, y) u(y) dy` for compactly supported `u` vanishing near
  `x`; `TauCeti.Amplitude.eqOn_offDiagonalKernel_of_forall` is the corresponding uniqueness.
* `TauCeti.Amplitude.quantizeAmplitudeValue_eq_smulPositions_add_integral` and
  `TauCeti.Amplitude.contDiff_one_sub_smul_offDiagonalKernel`: cutting the kernel off near the
  diagonal removes an operator with smooth kernel.
* `TauCeti.Amplitude.exists_hasNearDiagonalKernel_and_contDiff_kernel`: every `Op(a)` is a left
  quantization with kernel supported within distance `ε` of the diagonal, whose symbol has the
  asymptotic expansion of `a`, plus an operator with smooth kernel.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.21)–(1.28).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

namespace Amplitude

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-! ### Freezing the input position -/

/-- The symbol `(x, ξ) ↦ a(x, y, ξ)` obtained from an amplitude by freezing the input position
`y`. -/
def freezeInput (a : Amplitude n V W m) (y : CoordinateSpace n) : Symbol n V W m where
  coefficient p := a.coefficient (p.1, y, p.2)
  contDiff_coefficient := a.contDiff_coefficient.comp (by fun_prop)
  exists_bound K hK α β := by
    obtain ⟨C, hC0, hC⟩ := a.exists_bound (K ×ˢ {y}) (hK.prod isCompact_singleton) α [] β
    refine ⟨C, hC0, fun x hx ξ ↦ ?_⟩
    have hφ (z : CoordinateSpace n × CoordinateSpace n) :
        HasFDerivAt (fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1, y, p.2))
          ((ContinuousLinearMap.fst ℝ _ _).prod
            ((0 : CoordinateSpace n × CoordinateSpace n →L[ℝ] CoordinateSpace n).prod
              (ContinuousLinearMap.snd ℝ _ _))) z :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_const y z).prodMk hasFDerivAt_snd)
    have hdir : (mixedDirections α β).map ((ContinuousLinearMap.fst ℝ _ _).prod
        ((0 : CoordinateSpace n × CoordinateSpace n →L[ℝ] CoordinateSpace n).prod
          (ContinuousLinearMap.snd ℝ _ _))) = amplitudeDirections α [] β := by
      simp [mixedDirections_def, amplitudeDirections_def, Function.comp_def]
    have hsmooth : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦
        a.coefficient (p.1, y, p.2) := a.contDiff_coefficient.comp (by fun_prop)
    rw [mixedDeriv_eq_iteratedFDerivAlong _ _ (hsmooth.of_le (by simp)),
      iteratedFDerivAlong_comp_of_hasFDerivAt hφ a.contDiff_coefficient _ (by simp), hdir]
    exact hC x y ⟨hx, rfl⟩ ξ

@[simp]
theorem coefficient_freezeInput (a : Amplitude n V W m) (y : CoordinateSpace n)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.freezeInput y).coefficient p = a.coefficient (p.1, y, p.2) :=
  (rfl)

/-- Freezing the input position commutes with frequency derivatives. -/
theorem frequencyDeriv_freezeInput (j : Fin n) (a : Amplitude n V W m) (y : CoordinateSpace n) :
    Symbol.frequencyDeriv j (a.freezeInput y) = (frequencyDeriv j a).freezeInput y := by
  ext1
  funext ⟨x, ξ⟩
  have h : HasFDerivAt (fun ξ : CoordinateSpace n ↦ (x, y, ξ))
      ((0 : CoordinateSpace n →L[ℝ] CoordinateSpace n).prod
        ((0 : CoordinateSpace n →L[ℝ] CoordinateSpace n).prod (.id ℝ _))) ξ :=
    (hasFDerivAt_const x ξ).prodMk ((hasFDerivAt_const y ξ).prodMk (hasFDerivAt_id ξ))
  have hd := ((a.contDiff_coefficient.differentiable (by simp)) (x, y, ξ)).hasFDerivAt.comp ξ h
  rw [Symbol.coefficient_frequencyDeriv, coefficient_freezeInput, coefficient_frequencyDeriv]
  simpa [coordinateDeriv_singleton, Function.comp_def] using
    DFunLike.congr_fun hd.fderiv (EuclideanSpace.single j 1)

/-! ### The kernel off the diagonal -/

/-- The Schwartz kernel of the quantization of an amplitude `a`, off the diagonal: at `(x, y)` it
is the off-diagonal kernel of the symbol `(x, ξ) ↦ a(x, y, ξ)` with the input position frozen at
`y`, that is `(2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) a(x, y, ξ) dξ` after enough integrations by parts in `ξ`.
It has the junk value `0` on the diagonal. -/
def offDiagonalKernel (a : Amplitude n V W m) (x y : CoordinateSpace n) : V →L[ℂ] W :=
  Symbol.offDiagonalKernel (a.freezeInput y) x y

theorem offDiagonalKernel_def (a : Amplitude n V W m) (x y : CoordinateSpace n) :
    offDiagonalKernel a x y = Symbol.offDiagonalKernel (a.freezeInput y) x y :=
  (rfl)

/-- The off-diagonal kernel vanishes on the diagonal by convention. -/
@[simp]
theorem offDiagonalKernel_self (a : Amplitude n V W m) (x : CoordinateSpace n) :
    offDiagonalKernel a x x = 0 :=
  Symbol.offDiagonalKernel_self _ x

/-- The off-diagonal kernel at `(x, y)` only depends on the function `ξ ↦ a(x, y, ξ)`, and not on
the order at which the amplitude is regarded. -/
theorem offDiagonalKernel_congr {m' : ℝ} {a : Amplitude n V W m} {b : Amplitude n V W m'}
    {x y : CoordinateSpace n} (h : ∀ ξ, a.coefficient (x, y, ξ) = b.coefficient (x, y, ξ)) :
    offDiagonalKernel a x y = offDiagonalKernel b x y :=
  Symbol.offDiagonalKernel_congr (by simpa using h) y

/-- Multiplying an amplitude by a function `φ(x, y)` of the positions multiplies its kernel by
`φ`. -/
@[simp]
theorem offDiagonalKernel_smulPositions {φ : CoordinateSpace n × CoordinateSpace n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (a : Amplitude n V W m) (x y : CoordinateSpace n) :
    offDiagonalKernel (a.smulPositions φ hφ) x y = φ (x, y) • offDiagonalKernel a x y := by
  rw [offDiagonalKernel_def, offDiagonalKernel_def, ← Symbol.offDiagonalKernel_smul]
  exact Symbol.offDiagonalKernel_congr (fun ξ ↦ by simp) y

/-- For an amplitude of order `m < -n`, the off-diagonal kernel is the absolutely convergent
integral `(2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) a(x, y, ξ) dξ`, written with `ξ = 2πζ`. -/
theorem offDiagonalKernel_eq_integral (a : Amplitude n V W m) (hm : m < -n)
    {x y : CoordinateSpace n} (hxy : x ≠ y) :
    offDiagonalKernel a x y = ∫ ζ, 𝐞 ⟪ζ, x - y⟫ • a.coefficient (x, y, (2 * π) • ζ) := by
  rw [offDiagonalKernel_def, Symbol.offDiagonalKernel_eq_quantizationKernel _ hm hxy,
    quantizationKernel_def]
  simp only [coefficient_freezeInput]

/-- Differentiating an amplitude in `ξ_j` multiplies its kernel by `-i (x - y)_j`. -/
theorem offDiagonalKernel_frequencyDeriv (a : Amplitude n V W m) (j : Fin n)
    (x y : CoordinateSpace n) :
    offDiagonalKernel (frequencyDeriv j a) x y =
      -Complex.I • ((x - y) j : ℂ) • offDiagonalKernel a x y := by
  rw [offDiagonalKernel_def, ← frequencyDeriv_freezeInput, Symbol.offDiagonalKernel_frequencyDeriv,
    offDiagonalKernel_def]

/-! ### The kernel of the left symbol -/

/-- For `m < -n`, the double integrand in the kernel of the left symbol of `a` is integrable in
both frequencies. The scale `s = 2π` is that of the left symbol, and `s = 0` appears after a
translation in the frequency. -/
private theorem HasProperInputSupport.integrable_kernelIntegrand {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (hm : m < -n) (s : ℝ) (x v z : CoordinateSpace n) :
    Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦ (𝐞 ⟪q.1, v⟫ : ℂ) •
      (𝐞 ⟪q.2, z⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (x, y, (2 * π) • q.1 + s • q.2)) q.2)
      (volume.prod volume) := by
  obtain ⟨C, -, hC⟩ := ha.exists_norm_leftIntegrand_le (isCompact_singleton (x := x)) |s|
  have hchar (w : CoordinateSpace n) : Continuous fun θ : CoordinateSpace n ↦ (𝐞 ⟪θ, w⟫ : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have hF : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      𝓕 (fun y ↦ a.coefficient (x, y, (2 * π) • q.1 + s • q.2)) q.2 :=
    ha.continuous_fourier_slice.comp (f := fun q : CoordinateSpace n × CoordinateSpace n ↦
      (q.2, x, (2 * π) • q.1 + s • q.2)) (by fun_prop)
  have hξ : Integrable fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    simpa using integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (CoordinateSpace n)))
      (r := -m) (by simp only [finrank_euclideanSpace_fin]; linarith)
  have hζ : Integrable fun ζ : CoordinateSpace n ↦ C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) :=
    (hξ.comp_smul Real.two_pi_pos.ne').const_mul C
  refine (hζ.mul_prod (integrable_rpow_neg_one_add_norm_sq (r := n + 1) (by simp))).mono'
    (((hchar v).comp continuous_fst).smul
      (((hchar z).comp continuous_snd).smul hF)).aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have h := hC s le_rfl x rfl ((2 * π) • q.1) q.2
  rw [leftIntegrand_apply, norm_smul, Circle.norm_coe, one_mul] at h
  rwa [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]

/-- For `m < -n`, the absolutely convergent kernels of an amplitude with proper input support and
of its left symbol agree, by Fubini's theorem and Fourier inversion in the input position. -/
private theorem quantizationKernel_leftSymbol {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (hm : m < -n) (x y : CoordinateSpace n) :
    quantizationKernel (a.leftSymbol ha).coefficient x y =
      ∫ ζ, 𝐞 ⟪ζ, x - y⟫ • a.coefficient (x, y, (2 * π) • ζ) := by
  by_cases hVW : CompleteSpace (V →L[ℂ] W); swap
  · simp [quantizationKernel_def, integral_of_not_completeSpace hVW]
  set F : ℝ → CoordinateSpace n → CoordinateSpace n → CoordinateSpace n → V →L[ℂ] W :=
    fun s z ζ θ ↦ (𝐞 ⟪ζ, x - y⟫ : ℂ) • (𝐞 ⟪θ, z⟫ : ℂ) •
      𝓕 (fun y' ↦ a.coefficient (x, y', (2 * π) • ζ + s • θ)) θ with hF
  have hint (s : ℝ) (z : CoordinateSpace n) : Integrable
      (fun q : CoordinateSpace n × CoordinateSpace n ↦ F s z q.1 q.2) (volume.prod volume) :=
    ha.integrable_kernelIntegrand hm s x (x - y) z
  -- Translating `ζ` by `θ` moves the phase from `x` to `y` and removes the frequency shift.
  have hshift (ζ θ : CoordinateSpace n) : F (2 * π) x (ζ - θ) θ = F 0 y ζ θ := by
    have hphase : ⟪ζ - θ, x - y⟫ + ⟪θ, x⟫ = ⟪ζ, x - y⟫ + ⟪θ, y⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    simp only [hF, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, hphase, ← smul_add,
      sub_add_cancel, zero_smul, add_zero]
  calc quantizationKernel (a.leftSymbol ha).coefficient x y
      = ∫ ζ, ∫ θ, F (2 * π) x ζ θ := by
        simp only [quantizationKernel_def, coefficient_leftSymbol, Circle.smul_def, hF,
          integral_smul]
    _ = ∫ θ, ∫ ζ, F (2 * π) x ζ θ := integral_integral_swap (hint _ _)
    _ = ∫ θ, ∫ ζ, F 0 y ζ θ := by
        congr 1 with θ : 1
        rw [← integral_sub_right_eq_self _ θ]
        simp only [hshift]
    _ = ∫ ζ, ∫ θ, F 0 y ζ θ := (integral_integral_swap (hint _ _)).symm
    _ = _ := by
        congr 1 with ζ : 1
        have hf : Continuous fun y' ↦ a.coefficient (x, y', (2 * π) • ζ) :=
          a.contDiff_coefficient.continuous.comp (by fun_prop)
        have hf' : Integrable (𝓕 fun y' ↦ a.coefficient (x, y', (2 * π) • ζ)) := by
          -- This is the integrand of the left symbol at the scale `0`, up to a phase.
          have hc : Continuous (𝓕 fun y' ↦ a.coefficient (x, y', (2 * π) • ζ)) :=
            ha.continuous_fourier_slice.comp (f := fun θ : CoordinateSpace n ↦
              (θ, x, (2 * π) • ζ)) (by fun_prop)
          refine (ha.integrable_leftIntegrand 0 (x, (2 * π) • ζ)).mono hc.aestronglyMeasurable
            (.of_forall fun θ ↦ ?_)
          rw [leftIntegrand_apply, norm_smul, Circle.norm_coe, one_mul, zero_smul, add_zero]
        have hinv := congrFun (hf.fourierInv_fourier_eq
          (hf.integrable_of_hasCompactSupport (ha.hasCompactSupport_slice x _)) hf') y
        rw [Real.fourierInv_eq] at hinv
        simp only [hF, integral_smul, zero_smul, add_zero]
        simp only [← Circle.smul_def, hinv]

/-- **The kernel of the left symbol.** Off the diagonal, the kernel of an amplitude with proper
input support is the kernel of its left symbol. -/
@[simp]
theorem offDiagonalKernel_leftSymbol {a : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (x y : CoordinateSpace n) :
    Symbol.offDiagonalKernel (a.leftSymbol ha) x y = offDiagonalKernel a x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- Induct on the number of frequency derivatives needed to bring the order below `-n`.
  obtain ⟨k, hk⟩ := exists_nat_gt (m + n)
  induction k generalizing m with
  | zero =>
    have hm : m < -n := by
      rw [Nat.cast_zero] at hk
      linarith
    rw [Symbol.offDiagonalKernel_eq_quantizationKernel _ hm hxy,
      quantizationKernel_leftSymbol ha hm, offDiagonalKernel_eq_integral a hm hxy]
  | succ k ih =>
    obtain ⟨j, hj⟩ : ∃ j, (x - y) j ≠ 0 := by
      by_contra! h
      exact hxy (sub_eq_zero.1 (PiLp.ext h))
    have h := ih (ha.frequencyDeriv j) (by push_cast at hk; linarith)
    rw [← frequencyDeriv_leftSymbol ha, Symbol.offDiagonalKernel_frequencyDeriv,
      offDiagonalKernel_frequencyDeriv] at h
    exact smul_right_injective _ (Complex.ofReal_ne_zero.2 hj)
      (smul_right_injective _ (neg_ne_zero.2 Complex.I_ne_zero) h)

/-! ### Smoothness and kernel representation -/

/-- For input positions near a compact set, every amplitude agrees with one of proper input
support. -/
theorem exists_hasProperInputSupport_and_eventually_eq (a : Amplitude n V W m)
    {L : Set (CoordinateSpace n)} (hL : IsCompact L) :
    ∃ b : Amplitude n V W m, b.HasProperInputSupport ∧
      ∀ᶠ y in 𝓝ˢ L, ∀ x ξ, b.coefficient (x, y, ξ) = a.coefficient (x, y, ξ) := by
  obtain ⟨ψ, hψ, -, hψL⟩ := hL.exists_schwartzMap_cutoff isOpen_univ (Set.subset_univ L)
  refine ⟨a.smulPositions (fun p ↦ ψ p.2) ((ψ.smooth ⊤).comp contDiff_snd),
    hasProperInputSupport_iff.2 fun _ _ ↦ ⟨tsupport ψ, hψ, fun x _ y hy ξ ↦ ?_⟩,
    hψL.mono fun y hy x ξ ↦ ?_⟩
  · simp [image_eq_zero_of_notMem_tsupport hy]
  · simp [hy]

/-- **Smoothness off the diagonal.** The kernel of the quantization of an amplitude is smooth on
`{(x, y) | x ≠ y}`. -/
theorem contDiffOn_offDiagonalKernel (a : Amplitude n V W m) :
    ContDiffOn ℝ ∞ (Function.uncurry (offDiagonalKernel a)) {p | p.1 ≠ p.2} := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨b, hb, hba⟩ := a.exists_hasProperInputSupport_and_eventually_eq
    (isCompact_singleton (x := y))
  rw [nhdsSet_singleton] at hba
  have hopen : IsOpen {p : CoordinateSpace n × CoordinateSpace n | p.1 ≠ p.2} :=
    isOpen_ne_fun continuous_fst continuous_snd
  refine (((b.leftSymbol hb).contDiffOn_offDiagonalKernel.contDiffAt
    (hopen.mem_nhds hxy)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(continuous_snd.tendsto (x, y)).eventually hba] with p hp
  simp only [Function.uncurry_def, offDiagonalKernel_leftSymbol]
  exact offDiagonalKernel_congr fun ξ ↦ (hp p.1 ξ).symm

/-- On a compactly supported input, the quantization of an amplitude is a left quantization, by a
symbol which may be chosen uniformly for inputs supported in a fixed compact set, and which has
the same kernel there. -/
private theorem exists_symbol_quantizeSchwartzValue_eq [CompleteSpace V] (a : Amplitude n V W m)
    {L : Set (CoordinateSpace n)} (hL : IsCompact L) :
    ∃ c : Symbol n V W m,
      (∀ u : 𝓢(CoordinateSpace n, V), tsupport u ⊆ L → ∀ x,
        quantizeAmplitudeValue a.coefficient u x = quantizeSchwartzValue c.coefficient u x) ∧
      ∀ x, ∀ y ∈ L, Symbol.offDiagonalKernel c x y = offDiagonalKernel a x y := by
  obtain ⟨b, hb, hba⟩ := a.exists_hasProperInputSupport_and_eventually_eq hL
  have hba' (y) (hy : y ∈ L) := hba.self_of_nhdsSet y hy
  refine ⟨b.leftSymbol hb, fun u hu x ↦ ?_, fun x y hy ↦ ?_⟩
  · rw [quantizeSchwartzValue_leftSymbol]
    simpa using quantizeAmplitudeValue_eq_smul_of_forall_apply_eq (x := x)
      (c := b.coefficient) (c' := a.coefficient) (u := u) (w := u) 1 fun y ξ ↦ by
        by_cases hy : y ∈ tsupport u
        · rw [hba' y (hu hy), one_smul]
        · simp [image_eq_zero_of_notMem_tsupport hy]
  · rw [offDiagonalKernel_leftSymbol]
    exact offDiagonalKernel_congr (hba' y hy x)

/-- The quantization of an amplitude is additive on compactly supported Schwartz functions. -/
theorem quantizeAmplitudeValue_add_right [CompleteSpace V] (a : Amplitude n V W m)
    {u v : 𝓢(CoordinateSpace n, V)} (hu : HasCompactSupport u) (hv : HasCompactSupport v)
    (x : CoordinateSpace n) :
    quantizeAmplitudeValue a.coefficient (u + v) x =
      quantizeAmplitudeValue a.coefficient u x + quantizeAmplitudeValue a.coefficient v x := by
  obtain ⟨c, hc, -⟩ := a.exists_symbol_quantizeSchwartzValue_eq (hu.union hv)
  obtain ⟨C, -, hC⟩ := c.exists_bound_coefficient_slice x
  rw [hc u Set.subset_union_left, hc v Set.subset_union_right,
    hc (u + v) (tsupport_add u v)]
  exact quantizeSchwartzValue_add_right
    (c.continuous_coefficient_slice x).aestronglyMeasurable hC u v

section Kernel

variable [CompleteSpace V] [CompleteSpace W]

/-- **Kernel representation off the diagonal.** If a compactly supported Schwartz function `u`
vanishes near `x`, then `Op(a) u (x) = ∫ K_a(x, y) u(y) dy`. -/
theorem quantizeAmplitudeValue_eq_integral_offDiagonalKernel (a : Amplitude n V W m)
    {u : 𝓢(CoordinateSpace n, V)} (hu : HasCompactSupport u) {x : CoordinateSpace n}
    (hx : x ∉ tsupport u) :
    quantizeAmplitudeValue a.coefficient u x = ∫ y, offDiagonalKernel a x y (u y) := by
  obtain ⟨c, hc, hca⟩ := a.exists_symbol_quantizeSchwartzValue_eq hu
  rw [hc u subset_rfl, Symbol.quantizeSchwartzValue_eq_integral_offDiagonalKernel c hu hx]
  congr 1 with y
  by_cases hy : y ∈ tsupport u
  · rw [hca x y hy]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **Uniqueness of the kernel off the diagonal.** On an open set `U` not containing `x`, a kernel
`K` continuous on `U` that represents `u ↦ Op(a) u (x)` on the compactly supported Schwartz
functions supported in `U` is the off-diagonal kernel. -/
theorem eqOn_offDiagonalKernel_of_forall (a : Amplitude n V W m) {x : CoordinateSpace n}
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) (hxU : x ∉ U)
    {K : CoordinateSpace n → V →L[ℂ] W} (hK : ContinuousOn K U)
    (h : ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u → tsupport u ⊆ U →
      quantizeAmplitudeValue a.coefficient u x = ∫ y, K y (u y)) :
    Set.EqOn K (offDiagonalKernel a x) U := by
  have hK₀ : ContinuousOn (offDiagonalKernel a x) U :=
    a.contDiffOn_offDiagonalKernel.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy (hxy : x = y) ↦
        hxU (hxy ▸ hy)
  refine hU.eqOn_of_integral_clm_apply_eq (μ := volume) hK hK₀ fun u hu huU ↦ ?_
  rw [← h u hu huU,
    quantizeAmplitudeValue_eq_integral_offDiagonalKernel a hu fun hx ↦ hxU (huU hx)]

end Kernel

/-! ### Cutting the kernel off near the diagonal -/

section Cutoff

variable {φ : CoordinateSpace n × CoordinateSpace n → ℂ}

/-- **The removed kernel is smooth.** If `φ` is smooth and equal to `1` near the diagonal, the
kernel `(1 - φ(x, y)) K_a(x, y)` is smooth on all of `ℝⁿ × ℝⁿ`. -/
theorem contDiff_one_sub_smul_offDiagonalKernel (hφ : ContDiff ℝ ∞ φ)
    (hφ₁ : ∀ x, φ =ᶠ[𝓝 (x, x)] 1) (a : Amplitude n V W m) :
    ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦
      (1 - φ p) • offDiagonalKernel a p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨x, y⟩ ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · refine (contDiffAt_const (c := (0 : V →L[ℂ] W))).congr_of_eventuallyEq ?_
    filter_upwards [hφ₁ x] with p hp
    simp [hp]
  · have hopen : IsOpen {p : CoordinateSpace n × CoordinateSpace n | p.1 ≠ p.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    exact (contDiff_const.sub hφ).contDiffAt.smul
      (a.contDiffOn_offDiagonalKernel.contDiffAt (hopen.mem_nhds hxy))

/-- **Cutting the kernel off near the diagonal.** If `φ` is smooth and equal to `1` near `(x, x)`,
then on compactly supported Schwartz functions `Op(a) u (x)` is `Op(φ a) u (x)` plus the integral
of `u` against the removed kernel `(1 - φ(x, y)) K_a(x, y)`. -/
theorem quantizeAmplitudeValue_eq_smulPositions_add_integral [CompleteSpace V] [CompleteSpace W]
    (hφ : ContDiff ℝ ∞ φ) (a : Amplitude n V W m) {u : 𝓢(CoordinateSpace n, V)}
    (hu : HasCompactSupport u) {x : CoordinateSpace n} (hφ₁ : φ =ᶠ[𝓝 (x, x)] 1) :
    quantizeAmplitudeValue a.coefficient u x =
      quantizeAmplitudeValue (a.smulPositions φ hφ).coefficient u x +
        ∫ y, (1 - φ (x, y)) • offDiagonalKernel a x y (u y) := by
  -- Split `u` into `v = φ(x, ·) u` and `w = (1 - φ(x, ·)) u`; the latter vanishes near `x`.
  have hφx : ContDiff ℝ ∞ fun y ↦ φ (x, y) := hφ.comp (by fun_prop)
  have hvs : HasCompactSupport fun y ↦ φ (x, y) • u y := hu.smul_left
  have hws : HasCompactSupport fun y ↦ (1 - φ (x, y)) • u y := hu.smul_left
  set v := hvs.toSchwartzMap (hφx.smul (u.smooth ⊤))
  set w := hws.toSchwartzMap ((contDiff_const.sub hφx).smul (u.smooth ⊤))
  have hv' (y) : v y = φ (x, y) • u y := rfl
  have hw' (y) : w y = (1 - φ (x, y)) • u y := rfl
  have huvw : u = v + w := by
    ext y
    rw [add_apply, hv', hw', ← add_smul, add_sub_cancel, one_smul]
  have hxw : x ∉ tsupport w := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have hy : Filter.Tendsto (fun y ↦ (x, y)) (𝓝 x) (𝓝 (x, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    filter_upwards [hy.eventually hφ₁] with y hy
    simp [hw', hy]
  conv_lhs => rw [huvw]
  rw [a.quantizeAmplitudeValue_add_right hvs hws,
    quantizeAmplitudeValue_eq_integral_offDiagonalKernel a hws hxw]
  congr 1
  · simpa using quantizeAmplitudeValue_eq_smul_of_forall_apply_eq (x := x)
      (c := (a.smulPositions φ hφ).coefficient) (c' := a.coefficient) (u := v) (w := u) 1
      fun y ξ ↦ by simp [hv']
  · simp only [hw', map_smul]

/-- If the amplitude `a` vanishes at all pairs of positions at distance at least `R`, the kernel of
the quantization of its left symbol is supported within distance `R` of the diagonal. -/
theorem hasNearDiagonalKernel_leftSymbol {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) {R : ℝ}
    (hR : ∀ x y ξ, R ≤ dist x y → a.coefficient (x, y, ξ) = 0) :
    (a.leftSymbol ha).HasNearDiagonalKernel R := by
  refine Symbol.hasNearDiagonalKernel_iff.2 fun u x hu ↦ ?_
  by_cases hV : CompleteSpace V; swap
  · -- When `V` is incomplete, `𝓕 u = 0`, so the quantization is zero identically.
    simp [quantizeSchwartzValue_def, SchwartzMap.fourier_eq_zero_of_not_completeSpace hV]
  rw [quantizeSchwartzValue_leftSymbol]
  simpa using quantizeAmplitudeValue_eq_smul_of_forall_apply_eq (x := x)
    (c := a.coefficient) (c' := a.coefficient) (u := u) (w := u) 0 fun y ξ ↦ by
      by_cases hy : y ∈ Metric.ball x R
      · simp [hu y hy]
      · rw [hR x y ξ (not_lt.1 fun h ↦ hy (Metric.mem_ball'.2 h))]
        simp

/-- **Every amplitude is a properly supported left symbol up to an operator with smooth kernel.**
For every amplitude `a` of order `m` on `ℝⁿ`, with no support condition, and every `ε > 0`, there
are a symbol `c` of order `m` and a smooth kernel `R` on `ℝⁿ × ℝⁿ` such that

`Op(a) u (x) = Op(c) u (x) + ∫ R(x, y) u(y) dy` for compactly supported Schwartz functions `u`.

The kernel of `Op(c)` is supported within distance `ε` of the diagonal, and `c` is asymptotic to
`∑_γ (1 / γ!) ∂_ξ^γ D_y^γ a(x, y, ξ) |_{y = x}`, `D_y = -i ∂_y`, the sum of the terms
`TauCeti.Amplitude.leftTerm`. -/
theorem exists_hasNearDiagonalKernel_and_contDiff_kernel [CompleteSpace V] [CompleteSpace W]
    (a : Amplitude n V W m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n V W m) (R : CoordinateSpace n → CoordinateSpace n → V →L[ℂ] W),
      c.HasNearDiagonalKernel ε ∧
      (Symbol.inclusion (by simp) c : Symbol n V W (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum
        a.leftTerm ∧
      ContDiff ℝ ∞ (Function.uncurry R) ∧
      ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u → ∀ x,
        quantizeAmplitudeValue a.coefficient u x =
          quantizeSchwartzValue c.coefficient u x + ∫ y, R x y (u y) := by
  let χ : ContDiffBump (0 : CoordinateSpace n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  set φ : CoordinateSpace n × CoordinateSpace n → ℂ := fun p ↦ (χ (p.1 - p.2) : ℂ) with hφdef
  have hφ : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_fst.sub contDiff_snd))
  have hφ₁ (x : CoordinateSpace n) : φ =ᶠ[𝓝 (x, x)] 1 := by
    have hsub : Filter.Tendsto (fun p : CoordinateSpace n × CoordinateSpace n ↦ p.1 - p.2)
        (𝓝 (x, x)) (𝓝 0) := (continuous_fst.sub continuous_snd).tendsto' _ _ (sub_self x)
    filter_upwards [hsub.eventually χ.eventuallyEq_one] with p hp
    simp [hφdef, hp]
  have hφ₀ (x y : CoordinateSpace n) (h : ε ≤ dist x y) : φ (x, y) = 0 := by
    simp only [hφdef, Complex.ofReal_eq_zero]
    exact χ.zero_of_le_dist (by simpa [dist_eq_norm] using h)
  have hb : (a.smulPositions φ hφ).HasProperInputSupport :=
    hasProperInputSupport_smulPositions_of_lt_dist hφ (fun x y h ↦ hφ₀ x y h.le) a
  refine ⟨(a.smulPositions φ hφ).leftSymbol hb, fun x y ↦ (1 - φ (x, y)) • offDiagonalKernel a x y,
    hasNearDiagonalKernel_leftSymbol hb fun x y ξ h ↦ by simp [hφ₀ x y h], ?_,
    contDiff_one_sub_smul_offDiagonalKernel hφ hφ₁ a, fun u hu x ↦ ?_⟩
  · simpa only [funext (leftTerm_smulPositions hφ hφ₁ a)] using isAsymptoticSum_leftSymbol hb
  · rw [quantizeSchwartzValue_leftSymbol,
      quantizeAmplitudeValue_eq_smulPositions_add_integral hφ a hu (hφ₁ x)]
    simp only [smul_apply]

end Cutoff

end Amplitude

end TauCeti
