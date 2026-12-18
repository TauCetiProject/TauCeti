/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Constancy.Current
public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
import TauCeti.Analysis.Distribution.Rectifiable.TopDegree

/-!
# Integral constancy in top degree

Let `V` be a real inner product space of dimension `k + 1`, `o` an orientation and `Ω ⊆ V` a
connected open set. The constancy theorem
(`Orientation.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero`) says that a
top-degree current `T` on `Ω` with `∂T = 0` is `c • [[Ω]]` for a unique real `c`. If `T` is moreover
integer-rectifiable, in particular if it is locally integral, then `c` is an integer.

Represent `T` by a signed integer weight `m` in the fixed orientation using
`Orientation.exists_integer_weightedIntegrationCurrent_eq_of_isIntegerRectifiable`.
The injectivity of `Orientation.weightedIntegrationCurrent` gives `m = c` almost everywhere on
`Ω`; as `Ω` has positive measure, `c` is an integer.

## Main results

* `Distribution.IsIntegerRectifiable.exists_eq_zsmul_integrationCurrent`: an integer-rectifiable
  top-degree current with zero boundary on a connected open set is an integer multiple of `[[Ω]]`.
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
    [Fact (finrank ℝ V = k + 1)] (o : Orientation ℝ V (Fin (k + 1)))
    (hΩ : (Ω : Set V).Nonempty) {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsIntegerRectifiable T) {c : ℝ} (h : T = c • o.integrationCurrent Ω) :
    ∃ n : ℤ, c = n := by
  obtain ⟨m, -, hm, hTm, -⟩ :=
    o.exists_integer_weightedIntegrationCurrent_eq_of_isIntegerRectifiable hT
  have hmc := (o.weightedIntegrationCurrent_inj hm
    ((locallyIntegrable_const c).locallyIntegrableOn _)).1
      (hTm.symm.trans (h.trans (o.weightedIntegrationCurrent_const c).symm))
  have hpos : volume.restrict (Ω : Set V) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Ω.isOpen.measure_pos volume hΩ).ne'
  have : (ae (volume.restrict (Ω : Set V))).NeBot := ae_neBot.2 hpos
  obtain ⟨x, hx⟩ := hmc.exists
  exact ⟨m x, hx.symm⟩

/-- **Integral constancy in top degree.** On a connected open subset `Ω` of a real inner product
space of dimension `k + 1`, an integer-rectifiable top-degree current with zero boundary is an
integer multiple of the integration current `[[Ω]]` (for any orientation `o`). -/
theorem IsIntegerRectifiable.exists_eq_zsmul_integrationCurrent
    (o : Orientation ℝ V (Fin (k + 1))) (hV : finrank ℝ V = k + 1)
    (hΩ : IsConnected (Ω : Set V)) {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsIntegerRectifiable T) (hdT : T ∘L extDerivCLM = 0) :
    ∃ n : ℤ, T = n • o.integrationCurrent Ω := by
  obtain ⟨c, hc, -⟩ :=
    o.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero hV hΩ hdT
  let : Fact (finrank ℝ V = k + 1) := ⟨hV⟩
  obtain ⟨n, rfl⟩ := exists_int_eq_of_isIntegerRectifiable_eq_smul o hΩ.nonempty hT hc
  exact ⟨n, hc.trans (Int.cast_smul_eq_zsmul ℝ n (o.integrationCurrent Ω))⟩

/-- **Integral constancy for locally integral currents in top degree.** On a connected open subset
`Ω` of a real inner product space of dimension `k + 1`, a locally integral top-degree current with
zero boundary is an integer multiple of `[[Ω]]` (for any orientation `o`). -/
theorem IsLocallyIntegral.exists_eq_zsmul_integrationCurrent
    (o : Orientation ℝ V (Fin (k + 1))) (hV : finrank ℝ V = k + 1)
    (hΩ : IsConnected (Ω : Set V)) {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsLocallyIntegral T) (hdT : T ∘L extDerivCLM = 0) :
    ∃ n : ℤ, T = n • o.integrationCurrent Ω :=
  hT.isIntegerRectifiable.exists_eq_zsmul_integrationCurrent o hV hΩ hdT

end Distribution
