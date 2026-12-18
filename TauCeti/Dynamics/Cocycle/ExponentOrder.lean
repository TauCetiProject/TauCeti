/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.FurstenbergKesten
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Dynamics.Ergodic.Function
import TauCeti.Dynamics.Cocycle.Measure
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Order, sum and invariance of the Lyapunov exponents

Let `T` preserve a finite measure `μ` and let `A : Ω → E →L[ℝ] E` be a linear generator over `T`
on a real inner product space of finite dimension `d`, almost everywhere invertible, with
`log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` integrable. By the Furstenberg–Kesten theorem
(`MeasureTheory.MeasurePreserving.tendsto_lyapunovSum`) the Lyapunov exponents
`λ_i = lyapunovExponent A T i` exist almost everywhere. This file proves that almost everywhere

* they are listed in decreasing order: `λ_j ≤ λ_i` for `i ≤ j < d`;
* their sum `λ_0 + ⋯ + λ_{d-1}` is the conditional expectation of `log |det A|` given the
  `T`-invariant σ-algebra;
* they are `T`-invariant, and constant when `T` is ergodic.

The order comes from the log-concavity `‖⋀ᵏB‖ ‖⋀ᵏ⁺²B‖ ≤ ‖⋀ᵏ⁺¹B‖²` of the volume growths, which
passes to the limits. For the sum, `‖⋀ᵈA_n‖ = |det A_n|` is multiplicative along the orbit, so
`(1 / n) log ‖⋀ᵈA_n‖` is the Birkhoff average of `log |det A|`, and Birkhoff's pointwise ergodic
theorem identifies its limit. The invariance holds at every point where `A` is invertible.

## Main results

* `TauCeti.lyapunovExponent_le_of_tendsto`: at a point where the cocycle is invertible and all
  the defining limits exist, the exponents are in decreasing order.
* `TauCeti.log_wedgeNorm_finrank_cocycle`: `log ‖⋀ᵈA_n(x)‖` is the Birkhoff sum of `log |det A|`.
* `TauCeti.lyapunovExponent_comp_ae`: the exponents are invariant almost everywhere.
* `MeasureTheory.MeasurePreserving.lyapunovExponent_antitone`: the exponents are almost
  everywhere in decreasing order.
* `MeasureTheory.MeasurePreserving.sum_lyapunovExponent`: their sum is the invariant conditional
  expectation of `log |det A|`.
* `Ergodic.exists_lyapunovExponent_ae_eq`: for ergodic `T` the exponents are almost everywhere
  constant.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 4.1, pp. 38–39, and (4.40), p. 56.
* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 10.1.8 and (10.7), pp. 207–208.
-/

public section

open Filter MeasureTheory Module Topology ContinuousLinearMap
open scoped Ring

namespace TauCeti

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Ω → E →L[ℝ] E} {T : Ω → Ω} {x : Ω}

/-! ### Pointwise statements -/

/-- **The exponents are in decreasing order.** At a point `x` where every `A_n(x)` is invertible
and `(1 / n) log ‖⋀ᵏA_n(x)‖` converges for every `k ≤ d = dim E`, the exponents of index below
`d` decrease: `λ_j(x) ≤ λ_i(x)` for `i ≤ j < d`. -/
theorem lyapunovExponent_le_of_tendsto (hx : ∀ n, IsUnit (cocycle A T n x))
    (hlim : ∀ k ≤ finrank ℝ E, ∃ l,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (wedgeNorm k (cocycle A T n x))) atTop (𝓝 l))
    {i j : ℕ} (hij : i ≤ j) (hj : j < finrank ℝ E) :
    lyapunovExponent A T j x ≤ lyapunovExponent A T i x := by
  -- Each `A_n(x)` is injective, so its rank is `d`.
  have hrank n :
      finrank ℝ (LinearMap.range ((cocycle A T n x : E →L[ℝ] E) : E →ₗ[ℝ] E)) = finrank ℝ E := by
    obtain ⟨u, hu⟩ := hx n
    exact LinearMap.finrank_range_of_inj (hu ▸ (ContinuousLinearEquiv.unitsEquiv ℝ E u).injective)
  -- Consecutive exponents decrease, by log-concavity of the volume growths.
  have hstep m (hm : m + 1 < finrank ℝ E) :
      lyapunovExponent A T (m + 1) x ≤ lyapunovExponent A T m x := by
    have h k (hk : k ≤ finrank ℝ E) := tendsto_lyapunovSum_iff.2 (hlim k hk)
    have hconc : lyapunovSum A T m x + lyapunovSum A T (m + 2) x ≤
        2 * lyapunovSum A T (m + 1) x := by
      refine le_of_tendsto_of_tendsto' ((h m (by omega)).add (h (m + 2) (by omega)))
        ((h (m + 1) (by omega)).const_mul 2) fun n ↦ ?_
      rw [← mul_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (log_wedgeNorm_add_log_wedgeNorm_le ((hrank n).symm ▸ (by omega)))
        (inv_nonneg.2 n.cast_nonneg)
    rw [lyapunovExponent_def, lyapunovExponent_def]
    linarith
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (hstep j hj).trans (ih (by omega))

/-- Along an orbit of invertible generators, the logarithm of the top volume growth
`‖⋀ᵈA_n(x)‖ = |det A_n(x)|` is the Birkhoff sum of `log |det A|`. -/
theorem log_wedgeNorm_finrank_cocycle {n : ℕ} (hx : ∀ j < n, IsUnit (A (T^[j] x))) :
    Real.log (wedgeNorm (finrank ℝ E) (cocycle A T n x)) =
      birkhoffSum T (fun y ↦ Real.log |LinearMap.det (A y : E →ₗ[ℝ] E)|) n x := by
  induction n with
  | zero => simp [wedgeNorm_finrank]
  | succ n ih =>
    have hdet (B : E →L[ℝ] E) (hB : IsUnit B) : LinearMap.det (B : E →ₗ[ℝ] E) ≠ 0 :=
      (LinearMap.isUnit_det _ (hB.map toLinearMapRingHom)).ne_zero
    rw [cocycle_succ, birkhoffSum_succ_apply, ← ih fun j hj ↦ hx j (by omega), wedgeNorm_finrank,
      wedgeNorm_finrank, mul_def, toLinearMap_comp, LinearMap.det_comp, abs_mul,
      Real.log_mul (abs_ne_zero.2 (hdet _ (hx n n.lt_succ_self)))
        (abs_ne_zero.2 (hdet _ (isUnit_cocycle fun j hj ↦ hx j (by omega)))), add_comm]

/-- At a point whose orbit meets only invertible generators, if the Birkhoff averages of
`log |det A|` converge to `l`, then the sum `lyapunovSum A T (dim E) x` of all the exponents
is `l`. -/
theorem lyapunovSum_finrank_eq_of_tendsto (hx : ∀ j, IsUnit (A (T^[j] x))) {l : ℝ}
    (h : Tendsto (fun n ↦ birkhoffAverage ℝ T
      (fun y ↦ Real.log |LinearMap.det (A y : E →ₗ[ℝ] E)|) n x) atTop (𝓝 l)) :
    lyapunovSum A T (finrank ℝ E) x = l :=
  lyapunovSum_eq_of_tendsto <| h.congr fun n ↦ by
    rw [birkhoffAverage, smul_eq_mul, log_wedgeNorm_finrank_cocycle fun j _ ↦ hx j]

/-- **The exponents are invariant.** Almost everywhere `λ_i(T x) = λ_i(x)` for every `i`; this
needs only the almost everywhere invertibility of the generator. -/
theorem lyapunovExponent_comp_ae [MeasurableSpace Ω] {μ : Measure Ω}
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) :
    ∀ᵐ x ∂μ, ∀ i, lyapunovExponent A T i (T x) = lyapunovExponent A T i x :=
  hinv.mono fun _ hx _ ↦ lyapunovExponent_apply hx

end TauCeti

open TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

namespace MeasureTheory.MeasurePreserving

/-- **The exponents are in decreasing order.** Under the hypotheses of the Furstenberg–Kesten
theorem, almost everywhere `λ_j ≤ λ_i` for `i ≤ j < dim E`. -/
theorem lyapunovExponent_antitone [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∀ᵐ x ∂μ, ∀ i j, i ≤ j → j < finrank ℝ E →
      lyapunovExponent A T j x ≤ lyapunovExponent A T i x := by
  filter_upwards [ae_all_iff.2 fun k ↦ (hT.tendsto_lyapunovSum hA hinv hA₁ hA₂ k).1,
    ae_all_iff.2 (hT.quasiMeasurePreserving.ae_isUnit_cocycle hinv)] with x hlim hx i j hij hj
  exact lyapunovExponent_le_of_tendsto hx (fun k _ ↦ ⟨_, hlim k⟩) hij hj

/-- **The sum of the exponents.** Under the hypotheses of the Furstenberg–Kesten theorem, the sum
`λ_0 + ⋯ + λ_{d-1}` of all the exponents is almost everywhere the conditional expectation of
`log |det A|` given the `T`-invariant σ-algebra. -/
theorem sum_lyapunovExponent [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    (fun x ↦ ∑ i ∈ Finset.range (finrank ℝ E), lyapunovExponent A T i x) =ᵐ[μ]
      μ[fun y ↦ Real.log |LinearMap.det (A y : E →ₗ[ℝ] E)| | MeasurableSpace.invariants T] := by
  have hf : Integrable (fun y ↦ Real.log |LinearMap.det (A y : E →ₗ[ℝ] E)|) μ := by
    simpa [wedgeNorm_finrank] using
      hT.integrable_log_wedgeNorm_cocycle hA hinv hA₁ hA₂ (finrank ℝ E) 1
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf,
    ae_all_iff.2 fun j ↦ (hT.quasiMeasurePreserving.iterate j).ae hinv] with x hx hu
  rw [sum_range_lyapunovExponent]
  exact lyapunovSum_finrank_eq_of_tendsto hu hx

end MeasureTheory.MeasurePreserving

/-- **Ergodic constancy.** For an ergodic `T` and under the hypotheses of the Furstenberg–Kesten
theorem, there are constants `c i` with `λ_i = c i` almost everywhere, for all `i` at once. -/
theorem Ergodic.exists_lyapunovExponent_ae_eq [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∃ c : ℕ → ℝ, ∀ᵐ x ∂μ, ∀ i, lyapunovExponent A T i x = c i := by
  have hS k := (hT.toMeasurePreserving.tendsto_lyapunovSum hA hinv hA₁ hA₂ k).2.1
  have h i : ∃ c, lyapunovExponent A T i =ᵐ[μ] Function.const Ω c :=
    hT.ae_eq_const_of_ae_eq_comp_ae (((hS (i + 1)).sub (hS i)).aestronglyMeasurable.congr
        (ae_of_all _ fun x ↦ (lyapunovExponent_def A T i x).symm))
      (hinv.mono fun _ hx ↦ lyapunovExponent_apply hx)
  choose c hc using h
  exact ⟨c, (ae_all_iff.2 hc).mono fun _ hx i ↦ hx i⟩
