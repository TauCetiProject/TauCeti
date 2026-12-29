/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Extension
import TauCeti.Analysis.Fourier.TestFunctionDensity
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Vanishing of shrinking frequency cutoffs

On a nonzero finite-dimensional real space, uniformly bounded Fourier multiplier
realizations whose symbols are supported in shrinking neighbourhoods of zero converge
strongly to zero on Bochner `Lᵖ`, for `1 < p < ∞`. No regularity of the symbols is needed.
The inverse Fourier core with frequency data vanishing near zero is dense at these
exponents, and every such datum is eventually annihilated.

This gives the low-frequency limit needed to reconstruct functions from homogeneous
frequency annuli: the inner cutoff disappears in norm as its support shrinks to zero.
The strict lower bound on the exponent is essential, since an integrable inverse
transform of frequency data vanishing near zero has integral zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.4 and 5.3.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace TauCeti.fourierInvLpDomain

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open MeasureTheory.Integrable in
/-- Inverse Fourier core inputs with compact frequency support away from zero are dense in
Bochner `Lᵖ` on a nonzero space when `1 < p < ∞`. -/
theorem dense_image_toLp_hasCompactSupport_zero_notMem_tsupport
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Dense ((toLp : fourierInvLpDomain V X p → Lp X p (volume : Measure V)) ''
      {a | HasCompactSupport (a : V → X) ∧ 0 ∉ tsupport (a : V → X)}) := by
  intro f
  refine (denseRange_toLp hp_top).induction_on f isClosed_closure fun a ↦ ?_
  apply EMetric.mem_closure_iff.2
  intro ε hε
  obtain ⟨ψ, hψd, hψc, hψ0, hψε⟩ :=
    exists_contDiff_hasCompactSupport_zero_notMem_tsupport_eLpNorm_sub_add_eLpNorm_fourierInv_sub_lt
      (integrable a) hp hp_top (memLp a) hε.ne'
  have hψi : Integrable ψ := hψd.continuous.integrable_of_hasCompactSupport hψc
  have hψp : MemLp (𝓕⁻ ψ) p volume := by
    rw [← funext (hψc.toSchwartzMap_toFun hψd), ← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ (hψc.toSchwartzMap hψd)).memLp p (zero_lt_one.trans hp).ne' volume
  let b : fourierInvLpDomain V X p := ⟨ψ, mem_fourierInvLpDomain.mpr ⟨hψi, hψp⟩⟩
  refine ⟨toLp b, ⟨b, ⟨hψc, hψ0⟩, rfl⟩, ?_⟩
  rw [toLp_def, toLp_def, Lp.edist_toLp_toLp]
  exact le_add_self.trans_lt hψε

end TauCeti.fourierInvLpDomain

namespace TauCeti

variable {V X Y ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Uniformly bounded Fourier multiplier realizations converge strongly to zero if their
symbols eventually vanish almost everywhere outside every neighbourhood of the origin. -/
theorem tendsto_apply_zero_of_fourier_support_shrinks {l : Filter ι}
    {m : ι → V → X →L[ℂ] Y}
    {T : ι → Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)}
    (hp : 1 < p) (hp_top : p ≠ ∞) {C : ℝ} (hbound : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (hT : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T i (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m i ξ (a ξ)))
    (hm : ∀ s ∈ 𝓝 (0 : V), ∀ᶠ i in l, ∀ᵐ ξ ∂volume, ξ ∉ s → m i ξ = 0)
    (f : Lp X p (volume : Measure V)) :
    Tendsto (fun i ↦ T i f) l (𝓝 0) := by
  refine ContinuousLinearMap.tendsto_apply_of_dense
    (TauCeti.fourierInvLpDomain.dense_image_toLp_hasCompactSupport_zero_notMem_tsupport hp hp_top)
    (g := 0) hbound ?_ f
  rintro _ ⟨a, ⟨_, ha⟩, rfl⟩
  have hz : (tsupport (a : V → X))ᶜ ∈ 𝓝 (0 : V) :=
    (isClosed_tsupport (a : V → X)).isOpen_compl.mem_nhds ha
  apply tendsto_const_nhds.congr'
  filter_upwards [hm _ hz] with i hi
  have heq : (fun ξ ↦ m i ξ ((a : V → X) ξ)) =ᵐ[volume] (0 : V → Y) := by
    filter_upwards [hi] with ξ hξm
    by_cases hξ : ξ ∈ tsupport (a : V → X)
    · simp [hξm (by simpa using hξ)]
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  apply Eq.symm
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hout := hT i a (TauCeti.fourierInvLpDomain.integrable a)
    (TauCeti.fourierInvLpDomain.memLp a)
  rw [funext (Real.fourierInv_congr_ae heq)] at hout
  have hzero : 𝓕⁻ (0 : V → Y) = 0 := by
    ext x
    simp [Real.fourierInv_eq]
  rw [hzero] at hout
  rw [TauCeti.fourierInvLpDomain.toLp_def]
  exact hout

end TauCeti
