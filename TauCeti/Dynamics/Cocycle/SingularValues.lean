/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.FurstenbergKesten
public import TauCeti.Dynamics.Cocycle.SlowSubspace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.RCLike.NormSMul

/-!
# Singular value growth and the dimension of slow subspaces

For a linear cocycle satisfying the hypotheses of the Furstenberg–Kesten theorem,
the exponential growth rates of its singular values are the Lyapunov exponents, with
multiplicity. Indeed, the logarithm of each singular value is the difference of two
consecutive logarithmic volume growths.

This gives one inequality in the dimension formula for the Oseledets filtration. On the
slow subspace at rate `t`, uniform boundedness upgrades the growth bound for each vector
to a bound on the restricted operator norm. By the min–max principle this controls all
singular values starting at the codimension of the slow subspace. Their exponents are
therefore at most `t`.

## Main results

* `MeasureTheory.MeasurePreserving.tendsto_log_singularValues_cocycle` identifies the
  singular value growth rates simultaneously at almost every point.
* `MeasureTheory.MeasurePreserving.ae_finrank_slowSubspace_le` bounds the dimension of
  each slow subspace by the number of exponents at or below its rate.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 7.1.2, p. 139,
  and (10.9), p. 208.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge University Press, 2014,
  Theorem 4.1, pp. 38–39.
-/

public section

open Filter MeasureTheory Module Topology ContinuousLinearMap
open scoped Ring InnerProductSpace

variable {Ω E : Type*} {T : Ω → Ω} {x : Ω}

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

section NormedSpace

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {A : Ω → E →L[𝕜] E} {t : ℝ}

/-- On a complete slow subspace, the exponential growth bound holds uniformly on the
unit ball. The generator need not be invertible. -/
theorem exists_norm_comp_subtypeL_slowSubspace_le [CompleteSpace (slowSubspace A T x t)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖cocycle A T n x ∘L (slowSubspace A T x t).subtypeL‖ ≤
      C * Real.exp (n * (t + ε)) := by
  let V := slowSubspace A T x t
  let g := fun n : ℕ ↦
    (((Real.exp (n * (t + ε)))⁻¹ : ℝ) : 𝕜) • (cocycle A T n x ∘L V.subtypeL)
  have h (v : V) : ∃ C, ∀ n, ‖g n v‖ ≤ C := by
    obtain ⟨C, hC⟩ := mem_slowSubspace_iff.mp v.property ε hε
    refine ⟨C, fun n ↦ ?_⟩
    simp only [g, smul_apply, comp_apply, Submodule.subtypeL_apply,
      RCLike.norm_ofReal_smul_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _)),
      inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (hC n).trans_eq (mul_comm _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus h
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun n ↦ ?_⟩
  have hn := (hC n).trans (le_max_left C 1)
  dsimp only [g] at hn
  rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos (Real.exp_pos _),
    inv_mul_le_iff₀ (Real.exp_pos _)] at hn
  exact hn.trans_eq (mul_comm _ _)

end NormedSpace

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {A : Ω → E →L[𝕜] E}

/-- If the singular values have exponential growth rates `rate i` along an orbit of invertible
operators, then the dimension of the slow subspace at `t` is bounded by the number of
indices with `rate i ≤ t`. -/
theorem finrank_slowSubspace_le_of_tendsto_log_singularValues
    (hx : ∀ n, IsUnit (cocycle A T n x)) {rate : ℕ → ℝ}
    (hlim : ∀ i < finrank 𝕜 E, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      Real.log ((cocycle A T n x).toLinearMap.singularValues i)) atTop (𝓝 (rate i))) (t : ℝ) :
    finrank 𝕜 (slowSubspace A T x t) ≤
      ((Finset.range (finrank 𝕜 E)).filter fun i ↦ rate i ≤ t).card := by
  let V := slowSubspace A T x t
  have hdim := V.finrank_add_finrank_orthogonal
  have hcard : finrank 𝕜 V = (Finset.Ico (finrank 𝕜 Vᗮ) (finrank 𝕜 E)).card := by
    rw [Nat.card_Ico]
    omega
  refine hcard.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  obtain ⟨hi, hid⟩ := Finset.mem_Ico.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hid, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := exists_norm_comp_subtypeL_slowSubspace_le
    (A := A) (T := T) (x := x) (t := t) hε
  have hrate : Tendsto (fun n : ℕ ↦ Real.log C / n + (t + ε)) atTop (𝓝 (t + ε)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).add_const (t + ε)
  refine le_of_tendsto_of_tendsto (hlim i hid) hrate ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hrank : Module.rank 𝕜 Vᗮ ≤ i := by rwa [← finrank_eq_rank, Nat.cast_le]
  have hσ := NNReal.coe_le_coe.mpr
    ((cocycle A T n x).singularValue_le_nnnorm_comp_orthogonal hrank)
  rw [singularValue_eq_linearMap_singularValues, Submodule.orthogonal_orthogonal, coe_nnNorm] at hσ
  have hp := (cocycle A T n x).toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
    (isHomeomorph_of_isUnit (hx n)).injective i hid
  have hlog := Real.log_le_log hp (hσ.trans (hbound n))
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [inv_mul_le_iff₀ hn', mul_add, mul_div_cancel₀ _ hn'.ne']
  exact hlog

end TauCeti

open TauCeti

namespace MeasureTheory.MeasurePreserving

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

/-- Under the Furstenberg–Kesten hypotheses, each Lyapunov exponent is integrable,
in particular almost everywhere measurable. -/
theorem integrable_lyapunovExponent (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) (i : ℕ) :
    Integrable (lyapunovExponent A T i) μ := by
  have h k := (hT.tendsto_lyapunovSum hA hinv hA₁ hA₂ k).2.1
  rw [funext (lyapunovExponent_def A T i)]
  exact (h (i + 1)).sub (h i)

/-- Almost everywhere, the normalized logarithms of all singular values of the cocycle
converge to the corresponding Lyapunov exponents. -/
theorem tendsto_log_singularValues_cocycle (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∀ᵐ x ∂μ, ∀ i < finrank ℝ E,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log ((cocycle A T n x).toLinearMap.singularValues i)) atTop
        (𝓝 (lyapunovExponent A T i x)) := by
  have h k := (hT.tendsto_lyapunovSum hA hinv hA₁ hA₂ k).1
  filter_upwards [ae_all_iff.2 h,
    ae_all_iff.2 (hT.quasiMeasurePreserving.ae_isUnit_cocycle hinv)] with x hlim hx
  intro i hi
  rw [lyapunovExponent_def]
  refine ((hlim (i + 1)).sub (hlim i)).congr fun n ↦ ?_
  have hinj := (isHomeomorph_of_isUnit (hx n)).injective
  have hp := (cocycle A T n x).toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
    hinj i hi
  rw [wedgeNorm_succ, Real.log_mul (wedgeNorm_pos hinj hi.le).ne' hp.ne', mul_add,
    add_sub_cancel_left]

/-- Almost everywhere, simultaneously for every threshold `t`, the dimension of the slow
subspace is at most the number of Lyapunov exponents at most `t`, counted with multiplicity. -/
theorem ae_finrank_slowSubspace_le (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, finrank ℝ (slowSubspace A T x t) ≤
      ((Finset.range (finrank ℝ E)).filter fun i ↦ lyapunovExponent A T i x ≤ t).card := by
  filter_upwards [hT.tendsto_log_singularValues_cocycle hA hinv hA₁ hA₂,
    ae_all_iff.2 (hT.quasiMeasurePreserving.ae_isUnit_cocycle hinv)] with x hlim hx
  exact finrank_slowSubspace_le_of_tendsto_log_singularValues hx hlim

end MeasureTheory.MeasurePreserving
