/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.LpSpace.Modulation
import TauCeti.Analysis.PositiveDefinite.FourierAtom

/-!
# Centered shifts of Schwartz functions

On a finite-dimensional real inner product space `E`, the centered time-frequency shift
`TauCeti.TimeFrequencyAnalysis.centeredShift z` is the `L²` Schrödinger operator of `innerₗ E` at
the point `⟨1, ofAdd (-z.1, z.2)⟩` of its Heisenberg group
(`TauCeti.TimeFrequencyAnalysis.centeredShift_eq_schroedingerLp`). Taking `L²` classes commutes
with the Schrödinger operators of the Schwartz model (`LinearMap.toLp_schroedingerSchwartz`), so
the centered shift of the class of a Schwartz function is the class of a Schwartz function.

That Schwartz function is `u ↦ 𝐞 (-⟪z.1, z.2⟫ / 2) 𝐞 ⟪u, z.2⟫ f (u - z.1)`. By Leibniz's rule, the
`k`-th weight and the `n`-th derivative of it cost at most `2 ^ k (1 + ‖z.1‖) ^ k` and
`(1 + 2π ‖z.2‖) ^ n`, so its Schwartz seminorms grow at most polynomially in `z`.

The centered shifts `centeredShift (0, y)` are the modulations by `𝐞 ⟪·, y⟫`, so their
derivative in `L²` is that of
`MeasureTheory.Lp.hasFDerivAt_fderivModulation_of_ae_eq_fourierChar_inner_smul`; on the class of a
Schwartz function `f`, the derivative at `y = 0` in the direction `h` is the class of the Schwartz
function `2πi ⟪·, h⟫ f`.

## Main results

* `TauCeti.TimeFrequencyAnalysis.centeredShift_toLp`: the centered shift of the class of a
  Schwartz function is the class of a Schwartz function, its image under the Schwartz model of the
  Schrödinger representation.
* `TauCeti.TimeFrequencyAnalysis.schroedingerSchwartz_innerₗ_apply`: the formula for that
  Schwartz function.
* `TauCeti.TimeFrequencyAnalysis.seminorm_schroedingerSchwartz_le`: its seminorms grow at most
  polynomially in the point of the shift.
* `TauCeti.TimeFrequencyAnalysis.hasDerivAt_centeredShift_toLp`: the centered shifts
  `τ ↦ centeredShift (0, τ • h)` of the class of a Schwartz function `f` have derivative
  `2πi ⟪·, h⟫ f` at `0` in `L²`.
* `TauCeti.TimeFrequencyAnalysis.shift_toLp`: the time-frequency shift of the class of a Schwartz
  function is the class of a Schwartz function: the Schwartz function of `centeredShift_toLp`,
  multiplied by the phase `𝐞 (⟪z.1, z.2⟫ / 2)`
  (`TauCeti.TimeFrequencyAnalysis.shift_eq_smul_centeredShift`).

## References

* The centered shift is that of `TauCeti.Analysis.Fourier.STFT.Basic`; the Schwartz model of the
  Schrödinger representation and its comparison with the `L²` model are those of
  `TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Schwartz` and
  `TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Comparison`.
* The derivative of the modulations in `L²` is that of
  `TauCeti.Analysis.Fourier.LpSpace.Modulation`.
* The bound for the derivatives of the plane waves `𝐞 ⟪·, η⟫` is that of
  `TauCeti.Analysis.PositiveDefinite.FourierAtom`.
-/

public section

open MeasureTheory
open scoped SchwartzMap
open scoped InnerProductSpace Real

namespace TauCeti.TimeFrequencyAnalysis

-- The Heisenberg group of `innerₗ E` is the central extension with trivial action, as for
-- `centeredShift`.
attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The centered shift of the class of a Schwartz function `f` is the class of a Schwartz function:
the image of `f` under the Schrödinger operator of the Schwartz model
`LinearMap.schroedingerSchwartz` at the point that defines `centeredShift z`. -/
theorem centeredShift_toLp (z : E × E) (f : 𝓢(E, ℂ)) :
    centeredShift z (f.toLp 2 volume) =
      ((innerₗ E).schroedingerSchwartz (Circle.coeHom.compAddChar Real.fourierChar) ℂ
        (continuous_subtypeVal.comp Real.continuous_fourierChar)
        (fun s ↦ Circle.norm_coe (Real.fourierChar s))
        (fun _ ↦ continuous_id.inner continuous_const)
        ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩ f).toLp 2 volume :=
  (centeredShift_eq_schroedingerLp z _).trans (LinearMap.toLp_schroedingerSchwartz _ _ _ _ _).symm

/-- The time-frequency shift of the class of a Schwartz function `f` is the class of a Schwartz
function: the image of `f` under the Schrödinger operator of
`TauCeti.TimeFrequencyAnalysis.centeredShift_toLp`, multiplied by the phase `𝐞 (⟪z.1, z.2⟫ / 2)`
that separates `shift z` from `centeredShift z`. -/
theorem shift_toLp (z : E × E) (f : 𝓢(E, ℂ)) :
    shift z (f.toLp 2 volume) =
      ((Real.fourierChar (⟪z.1, z.2⟫_ℝ / 2) : ℂ) •
        (innerₗ E).schroedingerSchwartz (Circle.coeHom.compAddChar Real.fourierChar) ℂ
          (continuous_subtypeVal.comp Real.continuous_fourierChar)
          (fun s ↦ Circle.norm_coe (Real.fourierChar s))
          (fun _ ↦ continuous_id.inner continuous_const)
          ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩ f).toLp 2 volume := by
  rw [shift_eq_smul_centeredShift, centeredShift_toLp]
  simp only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Schwartz function whose class is `centeredShift z f`
(`TauCeti.TimeFrequencyAnalysis.centeredShift_toLp`) is
`u ↦ 𝐞 (-⟪z.1, z.2⟫ / 2) 𝐞 ⟪u, z.2⟫ f (u - z.1)`: a phase times the modulation by `𝐞 ⟪·, z.2⟫`
of the translate of `f` by `z.1`. -/
theorem schroedingerSchwartz_innerₗ_apply (z : E × E) (f : 𝓢(E, ℂ)) (u : E) :
    (innerₗ E).schroedingerSchwartz (Circle.coeHom.compAddChar Real.fourierChar) ℂ
        (continuous_subtypeVal.comp Real.continuous_fourierChar)
        (fun s ↦ Circle.norm_coe (Real.fourierChar s))
        (fun _ ↦ continuous_id.inner continuous_const)
        ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩ f u =
      (Real.fourierChar (-(⟪z.1, z.2⟫_ℝ / 2)) : ℂ) *
        ((Real.fourierChar ⟪u, z.2⟫_ℝ : ℂ) * f (u - z.1)) := by
  -- The character `Circle.coeHom.compAddChar 𝐞` is `𝐞` followed by the coercion `Circle → ℂ`.
  have hψ (s : ℝ) : Circle.coeHom.compAddChar Real.fourierChar s = (Real.fourierChar s : ℂ) := by
    rw [MonoidHom.coe_compAddChar, Function.comp_apply]
    exact Circle.coeHom_apply _
  refine (congrFun (LinearMap.schroedingerSchwartz_apply _ _ _ _ _) u).trans ?_
  rw [LinearMap.schroedinger_apply, hψ]
  simp [AddChar.map_add_eq_mul, sub_eq_add_neg, div_eq_mul_inv, mul_comm, mul_left_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Seminorms of centered shifts of a Schwartz function.** The Schwartz function whose class is
`centeredShift z f` (`TauCeti.TimeFrequencyAnalysis.centeredShift_toLp`), the modulation by
`𝐞 ⟪·, z.2⟫` of the translate `f (· - z.1)` up to a phase, satisfies
`p_{k,n} ≤ 2 ^ k (1 + ‖z.1‖) ^ k (1 + 2π ‖z.2‖) ^ n sup_{(j, m) ≤ (k, n)} p_{j,m}(f)`; so its
seminorms grow at most polynomially in `z`. -/
theorem seminorm_schroedingerSchwartz_le (z : E × E) (f : 𝓢(E, ℂ)) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n
        ((innerₗ E).schroedingerSchwartz (Circle.coeHom.compAddChar Real.fourierChar) ℂ
          (continuous_subtypeVal.comp Real.continuous_fourierChar)
          (fun s ↦ Circle.norm_coe (Real.fourierChar s))
          (fun _ ↦ continuous_id.inner continuous_const)
          ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩ f) ≤
      2 ^ k * (1 + ‖z.1‖) ^ k * (1 + 2 * π * ‖z.2‖) ^ n *
        (Finset.Iic (k, n)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) f := by
  set A := (Finset.Iic (k, n)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) f
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun u ↦ ?_
  have hcoe : ⇑((innerₗ E).schroedingerSchwartz (Circle.coeHom.compAddChar Real.fourierChar) ℂ
      (continuous_subtypeVal.comp Real.continuous_fourierChar)
      (fun s ↦ Circle.norm_coe (Real.fourierChar s)) (fun _ ↦ continuous_id.inner continuous_const)
      ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩ f) =
      (Real.fourierChar (-(⟪z.1, z.2⟫_ℝ / 2)) : ℂ) •
        fun u ↦ (Real.fourierChar ⟪u, z.2⟫_ℝ : ℂ) • f (u - z.1) :=
    funext fun u ↦ schroedingerSchwartz_innerₗ_apply z f u
  -- The translate obeys `‖u‖ ^ k ‖D^m f (u - z.1)‖ ≤ 2 ^ k (1 + ‖z.1‖) ^ k A` for `m ≤ n`, as
  -- `‖u‖ ≤ (1 + ‖z.1‖) (1 + ‖u - z.1‖)`.
  have htr (m : ℕ) (hm : m ≤ n) : ‖u‖ ^ k * ‖iteratedFDeriv ℝ m (fun u ↦ f (u - z.1)) u‖ ≤
      2 ^ k * (1 + ‖z.1‖) ^ k * A := by
    have hu : ‖u‖ ≤ (1 + ‖z.1‖) * (1 + ‖u - z.1‖) := by
      nlinarith [norm_le_norm_add_norm_sub' u z.1, norm_nonneg z.1, norm_nonneg (u - z.1)]
    have hf : (1 + ‖u - z.1‖) ^ k * ‖iteratedFDeriv ℝ m f (u - z.1)‖ ≤ 2 ^ k * A :=
      f.one_add_le_sup_seminorm_apply (m := (k, n)) le_rfl hm _
    rw [iteratedFDeriv_comp_sub]
    calc ‖u‖ ^ k * ‖iteratedFDeriv ℝ m f (u - z.1)‖
        ≤ (1 + ‖z.1‖) ^ k * ((1 + ‖u - z.1‖) ^ k * ‖iteratedFDeriv ℝ m f (u - z.1)‖) := by
          rw [← mul_assoc, ← mul_pow]; gcongr
      _ ≤ (1 + ‖z.1‖) ^ k * (2 ^ k * A) := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = 2 ^ k * (1 + ‖z.1‖) ^ k * A := by ring
  -- Leibniz's rule, with `‖D^j 𝐞 ⟪·, z.2⟫‖ ≤ (2π ‖z.2‖) ^ j`, and the binomial theorem.
  have hm := Real.contDiff_fourierChar_inner (E := E) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) z.2
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u ↦ f (u - z.1) :=
    (f.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have hmg : ContDiffAt ℝ n (fun u ↦ (Real.fourierChar ⟪u, z.2⟫_ℝ : ℂ) • f (u - z.1)) u :=
    (hm.smul hg).contDiffAt.of_le (by exact_mod_cast le_top)
  rw [hcoe, iteratedFDeriv_const_smul_apply hmg, norm_smul, Circle.norm_coe, one_mul]
  calc ‖u‖ ^ k * ‖iteratedFDeriv ℝ n (fun u ↦ (Real.fourierChar ⟪u, z.2⟫_ℝ : ℂ) • f (u - z.1)) u‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun u : E ↦ (Real.fourierChar ⟪u, z.2⟫_ℝ : ℂ)) u‖ *
          (‖u‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (fun u ↦ f (u - z.1)) u‖) := by
        refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hm hg u
          (by exact_mod_cast le_top)) (by positivity)).trans_eq ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * π * ‖z.2‖) ^ i *
          (2 ^ k * (1 + ‖z.1‖) ^ k * A) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.norm_iteratedFDeriv_fourierChar_inner_le z.2 i u) (by positivity))
          (htr _ (Nat.sub_le n i)) (by positivity) (by positivity)
    _ = 2 ^ k * (1 + ‖z.1‖) ^ k * (1 + 2 * π * ‖z.2‖) ^ n * A := by
        rw [add_comm 1 (2 * π * ‖z.2‖), add_pow _ 1 n, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The derivative of the modulations of a Schwartz function.** For a Schwartz function `f`
and a direction `h`, the centered shifts `τ ↦ centeredShift (0, τ • h)` of `f`, which modulate
`f` by `𝐞 ⟪·, τ • h⟫`, have derivative at `0` in `L²` the class of `ζ ↦ 2πi ⟪ζ, h⟫ f(ζ)`. -/
theorem hasDerivAt_centeredShift_toLp (f : 𝓢(E, ℂ)) (h : E) :
    HasDerivAt (fun τ : ℝ ↦ centeredShift (0, τ • h) (f.toLp 2 volume))
      ((SchwartzMap.smulLeftCLM ℂ (fun ζ : E ↦ (⟪ζ, h⟫_ℝ * (2 * π * Complex.I) : ℂ)) f).toLp 2
        volume) 0 := by
  -- `‖ζ‖ f(ζ)` is square integrable, and so is the Schwartz function `2πi ⟪ζ, h'⟫ f(ζ)`.
  have hf₁ : MemLp (fun ζ ↦ ‖ζ‖ • f ζ) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
    refine (f.integrable_norm_pow_mul_norm_sq 2).congr (.of_forall fun ζ ↦ ?_)
    simp [mul_pow]
  have hfh (h' : E) :
      MemLp (fun ζ ↦ (⟪ζ, h'⟫_ℝ * (2 * π * Complex.I) : ℂ) • f ζ) 2 volume := by
    convert (SchwartzMap.smulLeftCLM ℂ (fun ζ : E ↦ (⟪ζ, h'⟫_ℝ * (2 * π * Complex.I) : ℂ))
      f).memLp 2 two_ne_zero (μ := volume) using 1
    funext ζ
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  -- The centered shifts by `(0, y)` are the modulations `𝐞 ⟪·, y⟫ f`.
  have hmod : HasFDerivAt (fun y ↦ centeredShift (0, y) (f.toLp 2 volume))
      (Lp.fderivModulation hfh 0) 0 := by
    refine Lp.hasFDerivAt_fderivModulation_of_ae_eq_fourierChar_inner_smul
      (f.memLp 2 two_ne_zero) hf₁ hfh (fun y ↦ ?_) 0
    filter_upwards [coeFn_centeredShift (0, y) (f.toLp 2 volume), f.coeFn_toLp two_ne_zero]
      with ζ h1 h2
    simp [h1, h2]
  refine (hmod.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const h)
    (by simp)).congr_deriv (Lp.ext ?_)
  -- At `y = 0` the modulation is trivial, so the derivative is the class of `2πi ⟪ζ, h⟫ f(ζ)`.
  filter_upwards [Lp.coeFn_fderivModulation hfh 0 _,
    (SchwartzMap.smulLeftCLM ℂ (fun ζ : E ↦ (⟪ζ, h⟫_ℝ * (2 * π * Complex.I) : ℂ)) f).coeFn_toLp
      two_ne_zero] with ζ h1 h2
  rw [h1, h2, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp

end TauCeti.TimeFrequencyAnalysis
