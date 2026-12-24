/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Constancy.Current
public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
import TauCeti.Analysis.Distribution.Rectifiable.TopDegree.Basic

/-!
# Integral constancy in top degree

Let `V` be a real inner product space of dimension `k + 1`, `o` an orientation and `Ω ⊆ V` a
connected open set. The constancy theorem
(`Orientation.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero`) says that a
top-degree current `T` on `Ω` with `∂T = 0` is `c • [[Ω]]` for a unique real `c`. If `T` is moreover
integer-rectifiable, in particular if it is locally integral, then `c` is an integer.

Represent `T` by a signed integer weight `m` in the fixed orientation using
`Orientation.exists_integer_weightedIntegrationCurrent_eq_of_isIntegerRectifiable`.
The theorem `Orientation.weightedIntegrationCurrent_inj` gives `m = c` almost everywhere on
`Ω` for the two locally integrable weights. Since `Ω` has positive measure, `c` is an integer.

## Main results

* `Distribution.IsIntegerRectifiable.exists_eq_zsmul_integrationCurrent`: an integer-rectifiable
  top-degree current with zero boundary on a preconnected open set is an integer multiple of
  `[[Ω]]`.
* `Distribution.IsLocallyIntegral.exists_eq_zsmul_integrationCurrent`: the same for locally
  integral currents.

## References

* H. Federer, *Geometric Measure Theory*, 4.1.31.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2.
-/

public section

noncomputable section

open Set Filter TopologicalSpace TestFunction MeasureTheory Module
open scoped Distributions RealInnerProductSpace

namespace Distribution

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ}

/-- If an integer-rectifiable top-degree current is a real multiple `c` of the integration
current on a nonempty open set, then `c` is an integer. -/
private theorem exists_int_eq_of_isIntegerRectifiable_eq_smul
    {m : ℕ} [Fact (finrank ℝ V = m)] (o : Orientation ℝ V (Fin m))
    (hΩ : (Ω : Set V).Nonempty) {T : 𝓓(Ω, V [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsIntegerRectifiable T) {c : ℝ} (h : T = c • o.integrationCurrent Ω) :
    ∃ n : ℤ, c = n := by
  obtain ⟨w, -, hw, hTw, -⟩ :=
    o.exists_integer_weightedIntegrationCurrent_eq_of_isIntegerRectifiable hT
  have hwc := (o.weightedIntegrationCurrent_inj hw
    ((locallyIntegrable_const c).locallyIntegrableOn _)).1
      (hTw.symm.trans (h.trans (o.weightedIntegrationCurrent_const c).symm))
  have : (ae (volume.restrict (Ω : Set V))).NeBot :=
    ae_restrict_neBot.2 (Ω.isOpen.measure_ne_zero volume hΩ)
  obtain ⟨x, hx⟩ := hwc.exists
  exact ⟨w x, hx.symm⟩

/-- **Integral constancy in top degree.** On a preconnected open subset `Ω` of a real inner product
space of dimension `k + 1`, an integer-rectifiable top-degree current with zero boundary is an
integer multiple of the integration current `[[Ω]]` (for any orientation `o`). -/
theorem IsIntegerRectifiable.exists_eq_zsmul_integrationCurrent
    (o : Orientation ℝ V (Fin (k + 1))) (hV : finrank ℝ V = k + 1)
    (hΩ : IsPreconnected (Ω : Set V)) {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsIntegerRectifiable T) (hdT : T ∘L extDerivCLM = 0) :
    ∃ n : ℤ, T = n • o.integrationCurrent Ω := by
  rcases (Ω : Set V).eq_empty_or_nonempty with hΩ₀ | hΩ₀
  · -- There are no nonzero tests on the empty set.
    refine ⟨0, ContinuousLinearMap.ext fun ω ↦ ?_⟩
    have hω : ω = 0 := TestFunction.ext fun x ↦ ω.zero_on_compl (by simp [hΩ₀])
    simp [hω]
  obtain ⟨c, hc, -⟩ :=
    o.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero hV ⟨hΩ₀, hΩ⟩ hdT
  let : Fact (finrank ℝ V = k + 1) := ⟨hV⟩
  obtain ⟨n, rfl⟩ := exists_int_eq_of_isIntegerRectifiable_eq_smul o hΩ₀ hT hc
  exact ⟨n, hc.trans (Int.cast_smul_eq_zsmul ℝ n (o.integrationCurrent Ω))⟩

/-- **Integral constancy for locally integral currents in top degree.** On a preconnected open
subset `Ω` of a real inner product space of dimension `k + 1`, a locally integral top-degree
current with zero boundary is an integer multiple of `[[Ω]]` (for any orientation `o`). -/
theorem IsLocallyIntegral.exists_eq_zsmul_integrationCurrent
    (o : Orientation ℝ V (Fin (k + 1))) (hV : finrank ℝ V = k + 1)
    (hΩ : IsPreconnected (Ω : Set V)) {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsLocallyIntegral T) (hdT : T ∘L extDerivCLM = 0) :
    ∃ n : ℤ, T = n • o.integrationCurrent Ω :=
  hT.isIntegerRectifiable.exists_eq_zsmul_integrationCurrent o hV hΩ hdT

end Distribution
