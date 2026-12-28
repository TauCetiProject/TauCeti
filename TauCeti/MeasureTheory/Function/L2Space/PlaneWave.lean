/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Fourier

/-!
# Plane waves in `L²` of a finite measure

For a finite measure `F` on a real inner product space `E` and `t : E`, the plane wave
`ω ↦ exp(i⟪ω, t⟫)` has modulus one, so it lies in every `Lᵖ(F)`, in particular in `L²(F)`;
`MeasureTheory.Measure.expLp F t` is this element.
The inner products of plane waves are values of the characteristic function,
`⟪expLp F s, expLp F t⟫ = charFun F (t - s)` (`MeasureTheory.Measure.inner_expLp_expLp`).
For `E` complete and second countable the plane waves span a dense subspace of `L²(F)`
(`MeasureTheory.Measure.span_expLp_closure_eq_top`):
a function orthogonal to every plane wave has vanishing Fourier integrals against `F`, hence is
zero by `MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I`.

On the line, with frequencies scaled by `2π`, the inner products are the Fourier-convention
integrals `⟪expLp F (2πs), expLp F (2πt)⟫ = ∫ exp (2πiξ(t - s)) dF(ξ)`
(`MeasureTheory.Measure.inner_expLp_two_pi_mul`), and the scaled plane waves still span a dense
subspace (`MeasureTheory.Measure.span_expLp_two_pi_mul_closure_eq_top`).

These are the ingredients of the spectral representation of a stationary random field
(M. L. Stein, *Interpolation of Spatial Data*, Springer, 1999, §2.5–2.6, pp. 23–26).

Adapted from `expLp`, `inner_expLp_expLp` and `dense_span_expLp` in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/RandomFields/Spectral.lean`.

## Main definitions

* `MeasureTheory.Measure.expLp F t`: the plane wave `ω ↦ exp(i⟪ω, t⟫)` as an element of `L²(F)`.

## Main results

* `MeasureTheory.Measure.coeFn_expLp`: `expLp F t` is almost everywhere the plane wave.
* `MeasureTheory.Measure.inner_expLp_expLp`: `⟪expLp F s, expLp F t⟫ = charFun F (t - s)`.
* `MeasureTheory.Measure.ae_eq_of_hasDerivAt_expLp`: a derivative in `L²(F)` of plane waves along a
  curve is almost everywhere the pointwise derivative.
* `MeasureTheory.Measure.span_expLp_closure_eq_top`: the plane waves span a dense subspace of
  `L²(F)`.
* `MeasureTheory.Measure.inner_expLp_two_pi_mul`,
  `MeasureTheory.Measure.span_expLp_two_pi_mul_closure_eq_top`: the same on the line, with
  frequencies scaled by `2π`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal RealInnerProductSpace InnerProductSpace

namespace MeasureTheory.Measure

section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The plane wave `ω ↦ exp(i⟪ω, t⟫)` lies in every `Lᵖ` of a finite measure: it has
modulus `1`. -/
theorem memLp_exp_inner_mul_I {p : ℝ≥0∞} (F : Measure E) [IsFiniteMeasure F] (t : E) :
    MemLp (fun ω : E ↦ exp ((⟪ω, t⟫ : ℂ) * I)) p F := by
  refine MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ ?_)
  rw [norm_exp_ofReal_mul_I]

/-- The plane wave `ω ↦ exp(i⟪ω, t⟫)` as an element of `L²(F)`. -/
def expLp (F : Measure E) [IsFiniteMeasure F] (t : E) : Lp ℂ 2 F :=
  (memLp_exp_inner_mul_I F t).toLp _

/-- `expLp F t` is the `L²(F)` class of the plane wave `ω ↦ exp(i⟪ω, t⟫)`. -/
theorem expLp_def (F : Measure E) [IsFiniteMeasure F] (t : E) :
    expLp F t = (memLp_exp_inner_mul_I F t).toLp _ := by
  rw [expLp]

/-- `expLp F t` is almost everywhere the plane wave `ω ↦ exp(i⟪ω, t⟫)`. -/
theorem coeFn_expLp (F : Measure E) [IsFiniteMeasure F] (t : E) :
    expLp F t =ᵐ[F] fun ω ↦ exp ((⟪ω, t⟫ : ℂ) * I) := by
  rw [expLp_def]
  exact MemLp.coeFn_toLp _

/-- The `L²(F)` inner product of two plane waves is the characteristic function of `F` at the
difference of their frequencies. -/
@[simp] theorem inner_expLp_expLp (F : Measure E) [IsFiniteMeasure F] (s t : E) :
    ⟪expLp F s, expLp F t⟫_ℂ = charFun F (t - s) := by
  rw [L2.inner_def, charFun_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expLp F s, coeFn_expLp F t] with ω hs ht
  rw [hs, ht, RCLike.inner_apply, ← TauCeti.exp_mul_conj_exp_inner, mul_comm]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- If the plane waves along a differentiable curve `c` have a derivative in `L²(F)`, it is almost
everywhere the pointwise derivative `ω ↦ i⟪ω, c'⟫ exp(i⟪ω, c t⟫)`. -/
theorem ae_eq_of_hasDerivAt_expLp {F : Measure E} [IsFiniteMeasure F] {c : ℝ → E} {c' : E} {t : ℝ}
    {D : Lp ℂ 2 F} (hc : HasDerivAt c c' t) (h : HasDerivAt (fun s ↦ expLp F (c s)) D t) :
    D =ᵐ[F] fun ω ↦ exp ((⟪ω, c t⟫ : ℂ) * I) * ((⟪ω, c'⟫ : ℂ) * I) := by
  obtain ⟨s, hs, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp h.tendsto_slope_zero).exists_seq_tendsto_ae'
  have hcoe : ∀ᵐ ω ∂F, ∀ n, ((s n)⁻¹ • (expLp F (c (t + s n)) - expLp F (c t))) ω =
      (s n)⁻¹ • (exp ((⟪ω, c (t + s n)⟫ : ℂ) * I) - exp ((⟪ω, c t⟫ : ℂ) * I)) := by
    refine ae_all_iff.2 fun n ↦ ?_
    filter_upwards [Lp.coeFn_smul (s n)⁻¹ (expLp F (c (t + s n)) - expLp F (c t)),
      Lp.coeFn_sub (expLp F (c (t + s n))) (expLp F (c t)), coeFn_expLp F (c (t + s n)),
      coeFn_expLp F (c t)] with ω h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄]
  filter_upwards [hae, hcoe] with ω hω hω'
  have hd : HasDerivAt (fun u : ℝ ↦ exp ((⟪ω, c u⟫ : ℂ) * I))
      (exp ((⟪ω, c t⟫ : ℂ) * I) * ((⟪ω, c'⟫ : ℂ) * I)) t := by
    simpa using (((hasDerivAt_const t ω).inner ℝ hc).ofReal_comp.mul_const I).cexp
  exact tendsto_nhds_unique (hω.congr hω') (hd.tendsto_slope_zero.comp hs)

/-- For `E` complete and second countable, the plane waves span a dense subspace of `L²(F)`. -/
theorem span_expLp_closure_eq_top [CompleteSpace E] [SecondCountableTopology E]
    (F : Measure E) [IsFiniteMeasure F] :
    (Submodule.span ℂ (Set.range (expLp F))).topologicalClosure = ⊤ := by
  refine Submodule.topologicalClosure_eq_top_iff.mpr (eq_bot_iff.mpr fun g hg ↦ ?_)
  -- `g` is orthogonal to `expLp F (-t)`, so its Fourier integral at `t` vanishes.
  have h (t : E) : ∫ ω, g ω * exp ((⟪ω, t⟫ : ℂ) * I) ∂F = 0 := by
    rw [← (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨-t, rfl⟩),
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expLp F (-t)] with ω hω
    rw [RCLike.inner_apply, hω, TauCeti.conj_exp_inner_mul_I, neg_neg]
  refine (Submodule.mem_bot ℂ).mpr (Lp.ext ?_)
  exact (Integrable.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I
    ((Lp.memLp g).integrable one_le_two) h).trans (Lp.coeFn_zero ℂ 2 F).symm

/-! ### Plane waves on the line with `2π`-scaled frequencies -/

/-- On the line, the `L²(F)` inner product of the plane waves at the frequencies `2πs` and `2πt`
is the Fourier-convention integral `∫ exp (2πiξ(t - s)) dF(ξ)`. -/
theorem inner_expLp_two_pi_mul (F : Measure ℝ) [IsFiniteMeasure F] (s t : ℝ) :
    ⟪expLp F (2 * Real.pi * s), expLp F (2 * Real.pi * t)⟫_ℂ =
      ∫ ξ, exp (2 * Real.pi * ξ * ((t - s : ℝ) : ℂ) * I) ∂F := by
  rw [inner_expLp_expLp]
  simp_rw [← TauCeti.fourierAtom_neg_real]
  rw [TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul, smul_eq_mul]
  congr 1
  ring

/-- The plane waves `ξ ↦ exp (2πitξ)` span a dense subspace of `L²(F)` for every finite measure
`F` on the line. -/
theorem span_expLp_two_pi_mul_closure_eq_top (F : Measure ℝ) [IsFiniteMeasure F] :
    (Submodule.span ℂ (Set.range fun t : ℝ ↦ expLp F (2 * Real.pi * t))).topologicalClosure =
      ⊤ := by
  have hsurj : Function.Surjective fun t : ℝ ↦ 2 * Real.pi * t :=
    mul_left_surjective₀ (by positivity)
  rw [← Function.comp_def (expLp F) (fun t : ℝ ↦ 2 * Real.pi * t), hsurj.range_comp]
  exact span_expLp_closure_eq_top F

end MeasureTheory.Measure
