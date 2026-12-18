/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Mollifier

/-!
# Fourier multiplier bounds on trigonometric sums

Let `m` be a Fourier multiplier symbol with bound `C` on `Lᵖ(V; X) → Lᵖ(V; Y)` for some exponent
`p ≠ 0`, and let `f(y) = ∑ᵢ e(⟪aᵢ, y⟫) xᵢ` be a trigonometric sum with finitely many arbitrary
frequencies `aᵢ ∈ V`. If each `aᵢ` is a Lebesgue point of `ξ ↦ m ξ xᵢ`, then the transformed sum
`g(y) = ∑ᵢ e(⟪aᵢ, y⟫) m(aᵢ) xᵢ` satisfies

`inf_y ‖g(y)‖ ≤ C sup_y ‖f(y)‖`

(`TauCeti.FourierMultiplierBound.le_mul_of_forall_enorm_sum_fourierChar_smul_le`). This is a
deterministic transference principle: no independence of the frequencies is required, and they
may be rationally dependent. It applies whenever `‖g‖` and `‖f‖` are constant in `y`, as for the
two-sided unitary orbits `y ↦ U(y) A V(y)*` of an operator under two commuting unitary groups.

## The argument

Fix a compactly supported Schwartz window `φ` whose inverse transform `ψ = 𝓕⁻ φ` has nonzero
`Lᵖ` norm. For `ε > 0`, the dilated symbol `ξ ↦ m(ε ξ)` has the same bound `C`. Apply it to the
frequency datum `∑ᵢ φ(ξ - ε⁻¹ aᵢ) xᵢ`, whose inverse transform is `ψ(z) f(ε⁻¹ z)`, with `Lᵖ` norm
at most `sup ‖f‖ ‖ψ‖ₚ`. The output is `∑ᵢ e(⟪aᵢ, ε⁻¹ z⟫) 𝓕⁻(φ · m(aᵢ + ε ·) xᵢ)(z)`, and at the
Lebesgue points the packets `𝓕⁻(φ · m(aᵢ + ε ·) xᵢ)` tend to `ψ · m(aᵢ) xᵢ` pointwise
(`TauCeti.tendsto_fourierInv_smul_comp_add_smul_of_tendsto_average_norm_sub`). So the output is
pointwise at least `|ψ(z)| inf ‖g‖` minus an error tending to zero, and Fatou's lemma gives
`inf ‖g‖ ‖ψ‖ₚ ≤ C sup ‖f‖ ‖ψ‖ₚ`.

## References

* E. Berkson, T. A. Gillespie and P. S. Muhly, *Generalized analyticity in UMD spaces*,
  Ark. Mat. 27 (1989), 1–14 (transference from Fourier multipliers to unitary group actions).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.4 and 5.7 (transference of multipliers).
-/

public noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap Topology ENNReal NNReal FourierTransform RealInnerProductSpace Real

namespace TauCeti

variable {ι V X Y : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- The inverse Fourier transform of a translated window times a vector is the modulated inverse
transform of the window times that vector. -/
private theorem fourierInv_comp_sub_smul_const (φ : V → ℂ) (c : V) (x : X) (z : V) :
    𝓕⁻ (fun ξ ↦ φ (ξ - c) • x) z = (𝐞 ⟪c, z⟫ : ℂ) • 𝓕⁻ φ z • x := by
  rw [fourierInv_comp_sub_const (fun ξ ↦ φ ξ • x), Circle.smul_def]
  congr 1
  simpa only [Real.fourierInv_eq_fourier_neg] using fourier_smul_const φ x (-z)

/-- At a fixed dilation `ε > 0`, the dilated multiplier `ξ ↦ m(ε ξ)` applied to translated windows
bounds the modulated frequency packets of `m` by the trigonometric sum of the vectors. -/
private theorem eLpNorm_sum_fourierChar_smul_packet_le (h : FourierMultiplierBound p m C)
    (hp : p ≠ 0) (s : Finset ι) (a : ι → V) (x : ι → X) {α : ℝ≥0∞}
    (hα : ∀ y : V, ‖∑ i ∈ s, (𝐞 ⟪a i, y⟫ : ℂ) • x i‖ₑ ≤ α)
    (φ : 𝓢(V, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun z ↦ ∑ i ∈ s, (𝐞 ⟪a i, ε⁻¹ • z⟫ : ℂ) •
        𝓕⁻ (fun ξ ↦ φ ξ • m (a i + ε • ξ) (x i)) z) p volume ≤
      C * (α * eLpNorm (𝓕⁻ (φ : V → ℂ)) p volume) := by
  have hdil : FourierMultiplierBound p (fun ξ ↦ m (ε • ξ)) C := by
    simpa using h.comp_affine (Units.mk0 ε hε.ne' • ContinuousLinearEquiv.refl ℝ V) 0
  set ψ : V → ℂ := 𝓕⁻ (φ : V → ℂ) with hψ
  have hψc : Continuous ψ := φ.integrable.continuous_fourierInv
  have hψp : MemLp ψ p volume := by
    simpa only [hψ, ← SchwartzMap.fourierInv_coe] using (𝓕⁻ φ : 𝓢(V, ℂ)).memLp p hp
  let G : V → X := fun ξ ↦ ∑ i ∈ s, φ (ξ - ε⁻¹ • a i) • x i
  have hGi (i : ι) : Integrable (fun ξ ↦ φ (ξ - ε⁻¹ • a i) • x i) :=
    (φ.integrable.comp_sub_right _).smul_const _
  have hG : Integrable G := integrable_finsetSum _ fun i _ ↦ hGi i
  -- The inverse transform of the datum is the window times the rescaled trigonometric sum.
  have hGinv (z : V) : 𝓕⁻ G z = ψ z • ∑ i ∈ s, (𝐞 ⟪a i, ε⁻¹ • z⟫ : ℂ) • x i := by
    have hsum : G = ∑ i ∈ s, fun ξ ↦ φ (ξ - ε⁻¹ • a i) • x i := by
      ext ξ
      simp [G]
    rw [hsum, Real.fourierInv_finsetSum s fun i _ ↦ hGi i, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fourierInv_comp_sub_smul_const, real_inner_smul_left, real_inner_smul_right, smul_comm]
  have hGp : MemLp (𝓕⁻ G) p volume := by
    refine (hψp.norm.const_mul (∑ i ∈ s, ‖x i‖)).of_le
      hG.continuous_fourierInv.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [hGinv, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Circle.norm_coe, one_mul]
  -- The output of the dilated multiplier is the modulated sum of the packets.
  have hout : 𝓕⁻ (fun ξ ↦ m (ε • ξ) (G ξ)) = fun z ↦ ∑ i ∈ s, (𝐞 ⟪a i, ε⁻¹ • z⟫ : ℂ) •
      𝓕⁻ (fun ξ ↦ φ ξ • m (a i + ε • ξ) (x i)) z := by
    have hfun : (fun ξ ↦ m (ε • ξ) (G ξ)) = ∑ i ∈ s, fun ξ ↦
        (fun η ↦ φ η • m (a i + ε • η) (x i)) (ξ - ε⁻¹ • a i) := by
      ext ξ
      simp only [G, map_sum, map_smul, Finset.sum_apply, smul_sub, smul_inv_smul₀ hε.ne',
        add_sub_cancel]
    have hint (i : ι) : Integrable (fun ξ ↦
        (fun η ↦ φ η • m (a i + ε • η) (x i)) (ξ - ε⁻¹ • a i)) := by
      have := hdil.isFourierSymbol.integrable_apply (hGi i)
      simpa only [map_smul, smul_sub, smul_inv_smul₀ hε.ne', add_sub_cancel] using this
    ext z
    rw [hfun, Real.fourierInv_finsetSum s fun i _ ↦ hint i, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Circle.smul_def, real_inner_smul_left, real_inner_smul_right] using
      fourierInv_comp_sub_const (fun η ↦ φ η • m (a i + ε • η) (x i)) (ε⁻¹ • a i) z
  have hin : eLpNorm (𝓕⁻ G) p volume ≤ α * eLpNorm ψ p volume := by
    rw [← eLpNorm_eNorm ψ hψc.aestronglyMeasurable, ← eLpNorm_const_mul_ennreal
      hψc.aestronglyMeasurable.eNorm.aestronglyMeasurable]
    refine eLpNorm_mono_eNorm hG.continuous_fourierInv.aestronglyMeasurable fun z ↦ ?_
    rw [hGinv, eNorm_smul, eNorm_eq_self, mul_comm α]
    gcongr
    exact hα _
  rw [← hout]
  exact ((hdil.memLp_and_eLpNorm_le hG hGp).2).trans (by gcongr)

omit [CompleteSpace Y] in
/-- Pointwise lower envelope of a modulated sum of packets: if the modulated sum of the limits
`ψ • u i` has norm at least `|ψ| β`, then the modulated sum of the packets `T i` has norm at least
`|ψ| β` minus the total error `∑ᵢ ‖T i - ψ • u i‖`. -/
private theorem norm_mul_toReal_sub_le_norm_sum_smul (s : Finset ι) (c : ι → Circle) (u T : ι → Y)
    (ψ : ℂ) {β : ℝ≥0∞} (hβ : β ≤ ‖∑ i ∈ s, (c i : ℂ) • u i‖ₑ) :
    ‖ψ‖ * β.toReal - ∑ i ∈ s, ‖T i - ψ • u i‖ ≤ ‖∑ i ∈ s, (c i : ℂ) • T i‖ := by
  have hlow : ‖ψ‖ * β.toReal ≤ ‖∑ i ∈ s, (c i : ℂ) • (ψ • u i)‖ := by
    simp_rw [smul_comm _ ψ, ← Finset.smul_sum, norm_smul]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (hβ.trans_eq (ofReal_norm _).symm)
  have hdiff : ‖∑ i ∈ s, (c i : ℂ) • (ψ • u i) - ∑ i ∈ s, (c i : ℂ) • T i‖ ≤
      ∑ i ∈ s, ‖T i - ψ • u i‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← smul_sub, norm_smul, Circle.norm_coe, one_mul, norm_sub_rev]
  linarith [norm_sub_norm_le (∑ i ∈ s, (c i : ℂ) • (ψ • u i)) (∑ i ∈ s, (c i : ℂ) • T i)]

/-- The limiting estimate for one window: as the dilation tends to zero, the packets concentrate at
the Lebesgue points, and Fatou's lemma bounds `|𝓕⁻ φ| β` by the window bound of the inputs. -/
private theorem eLpNorm_norm_fourierInv_mul_toReal_le (h : FourierMultiplierBound p m C)
    (hp : p ≠ 0) (s : Finset ι) (a : ι → V) (x : ι → X)
    (ha : ∀ i ∈ s, Tendsto (fun r ↦ ⨍ ξ in Metric.ball (a i) r,
      ‖m ξ (x i) - m (a i) (x i)‖) (𝓝[>] 0) (𝓝 0))
    {α β : ℝ≥0∞} (hα : ∀ y : V, ‖∑ i ∈ s, (𝐞 ⟪a i, y⟫ : ℂ) • x i‖ₑ ≤ α)
    (hβ : ∀ y : V, β ≤ ‖∑ i ∈ s, (𝐞 ⟪a i, y⟫ : ℂ) • m (a i) (x i)‖ₑ)
    (φ : 𝓢(V, ℂ)) (hφc : HasCompactSupport (φ : V → ℂ)) :
    eLpNorm (fun z ↦ ‖𝓕⁻ (φ : V → ℂ) z‖ * β.toReal) p volume ≤
      C * (α * eLpNorm (𝓕⁻ (φ : V → ℂ)) p volume) := by
  set ψ : V → ℂ := 𝓕⁻ (φ : V → ℂ) with hψ
  have hψc : Continuous ψ := φ.integrable.continuous_fourierInv
  obtain ⟨⟨B, hB⟩, hmeas⟩ := isFourierSymbol_iff.mp h.isFourierSymbol
  have hlocal (i : ι) : LocallyIntegrable (fun ξ ↦ m ξ (x i)) volume :=
    (memLp_top_of_bound (hmeas (x i)) (B * ‖x i‖) (hB.mono fun ξ hξ ↦
      (m ξ).le_of_opNorm_le hξ (x i))).locallyIntegrable le_top
  -- The frequency packets, and the total error against their limiting values.
  let T : ℝ → ι → V → Y := fun ε i ↦ 𝓕⁻ (fun ξ ↦ φ ξ • m (a i + ε • ξ) (x i))
  have hTc (ε : ℝ) (i : ι) : Continuous (T ε i) := by
    by_cases hi : Integrable (fun ξ ↦ φ ξ • m (a i + ε • ξ) (x i))
    · exact hi.continuous_fourierInv
    · simp only [T, Real.fourierInv_eq_zero_of_not_integrable hi]
      exact continuous_const
  let err : ℝ → V → ℝ := fun ε z ↦ ∑ i ∈ s, ‖T ε i z - ψ z • m (a i) (x i)‖
  have herr (z : V) : Tendsto (fun ε ↦ err ε z) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum s fun i hi ↦
      ((tendsto_fourierInv_smul_comp_add_smul_of_tendsto_average_norm_sub φ.continuous hφc
        (hlocal i (a i)) (ha i hi) z).sub_const (ψ z • m (a i) (x i))).norm
    simpa only [err, T, ← hψ, sub_self, norm_zero, Finset.sum_const_zero] using this
  -- The truncated lower envelope of the output tends to `|ψ| β`.
  let Ψ : ℝ → V → ℝ := fun ε z ↦ max (‖ψ z‖ * β.toReal - err ε z) 0
  have hΨlim (z : V) : Tendsto (fun ε ↦ Ψ ε z) (𝓝[>] 0) (𝓝 (‖ψ z‖ * β.toReal)) := by
    have := ((tendsto_const_nhds (x := ‖ψ z‖ * β.toReal)).sub (herr z)).max
      (tendsto_const_nhds (x := (0 : ℝ)))
    simpa only [sub_zero, max_eq_left (by positivity : (0 : ℝ) ≤ ‖ψ z‖ * β.toReal)] using this
  have hΨle (ε : ℝ) (z : V) : ‖Ψ ε z‖ ≤ ‖∑ i ∈ s, (𝐞 ⟪a i, ε⁻¹ • z⟫ : ℂ) • T ε i z‖ := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (norm_mul_toReal_sub_le_norm_sum_smul s _ _ _ _ (hβ _)) (norm_nonneg _)
  have hΨc (ε : ℝ) : Continuous (Ψ ε) := by
    have : Continuous (err ε) := continuous_finsetSum _ fun i _ ↦
      ((hTc ε i).sub (hψc.smul continuous_const)).norm
    exact ((hψc.norm.mul continuous_const).sub this).max continuous_const
  refine Lp.eLpNorm_le_of_ae_tendsto (u := 𝓝[>] (0 : ℝ))
    (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_) (fun ε ↦ (hΨc ε).aestronglyMeasurable)
    (hψc.norm.mul continuous_const).aestronglyMeasurable (.of_forall hΨlim)
  exact (eLpNorm_mono (hΨc ε).aestronglyMeasurable (hΨle ε)).trans
    (eLpNorm_sum_fourierChar_smul_packet_le h hp s a x hα φ hε)

/-- **Deterministic transference for trigonometric sums.** Let `m` have Fourier multiplier bound
`C` at an exponent `p ≠ 0`, and let `a i` be a Lebesgue point of `ξ ↦ m ξ (x i)` for each `i ∈ s`.
If the trigonometric sum `y ↦ ∑ᵢ e(⟪a i, y⟫) x i` is bounded by `α` and the transformed sum
`y ↦ ∑ᵢ e(⟪a i, y⟫) m (a i) (x i)` is bounded below by `β`, then `β ≤ C α`. The frequencies are
arbitrary: they need not be independent or lie in a lattice. -/
theorem FourierMultiplierBound.le_mul_of_forall_enorm_sum_fourierChar_smul_le
    (h : FourierMultiplierBound p m C) (hp : p ≠ 0) (s : Finset ι) (a : ι → V) (x : ι → X)
    (ha : ∀ i ∈ s, Tendsto (fun r ↦ ⨍ ξ in Metric.ball (a i) r,
      ‖m ξ (x i) - m (a i) (x i)‖) (𝓝[>] 0) (𝓝 0))
    {α β : ℝ≥0∞} (hα : ∀ y : V, ‖∑ i ∈ s, (𝐞 ⟪a i, y⟫ : ℂ) • x i‖ₑ ≤ α)
    (hβ : ∀ y : V, β ≤ ‖∑ i ∈ s, (𝐞 ⟪a i, y⟫ : ℂ) • m (a i) (x i)‖ₑ) :
    β ≤ C * α := by
  obtain ⟨φ, hφc, hφ0⟩ :=
    SchwartzMap.exists_hasCompactSupport_and_eLpNorm_fourierInv_ne_zero (E := V) hp
  have hψc : Continuous (𝓕⁻ (φ : V → ℂ)) := φ.integrable.continuous_fourierInv
  have hψtop : eLpNorm (𝓕⁻ (φ : V → ℂ)) p volume ≠ ∞ := by
    simpa only [← SchwartzMap.fourierInv_coe] using
      ((𝓕⁻ φ : 𝓢(V, ℂ)).eLpNorm_lt_top p volume).ne
  have hβtop : β ≠ ∞ := ne_top_of_le_ne_top eNorm_ne_top (hβ 0)
  have hlim := eLpNorm_norm_fourierInv_mul_toReal_le h hp s a x ha hα hβ φ hφc
  -- The left side is `β ‖𝓕⁻ φ‖ₚ`; cancel the finite nonzero window norm.
  have hfun : (fun z ↦ ‖𝓕⁻ (φ : V → ℂ) z‖ * β.toReal) =
      β.toReal • fun z ↦ ‖𝓕⁻ (φ : V → ℂ) z‖ := by
    ext z
    simp [mul_comm]
  rw [hfun, eLpNorm_const_smul, eLpNorm_norm _ hψc.aestronglyMeasurable,
    Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hβtop, ← mul_assoc] at hlim
  exact (ENNReal.mul_le_mul_iff_left hφ0 hψtop).1 hlim

end TauCeti
