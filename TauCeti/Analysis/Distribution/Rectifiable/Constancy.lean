/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Constancy.Current
public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic

/-!
# Integral constancy in top degree

Let `V` be a real inner product space of dimension `k + 1`, `o` an orientation and `Ω ⊆ V` a
connected open set. The constancy theorem
(`Orientation.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero`) says that a
top-degree current `T` on `Ω` with `∂T = 0` is `c • [[Ω]]` for a unique real `c`. If `T` is moreover
integer-rectifiable, in particular if it is locally integral, then `c` is an integer.

Indeed `c • [[Ω]]` is the frame current of the constant multiplicity `c` and an orthonormal basis
(`OrthonormalBasis.integrationCurrent_eq_frameCurrent`), and a multiplicity of an
integer-rectifiable current is integer-valued almost everywhere on `Ω`
(`Distribution.IsIntegerRectifiable.ae_exists_eq_intCast`), hence at some point, since `Ω` has
positive measure.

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
open scoped Distributions

namespace Distribution

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ}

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
  -- An orthonormal basis with orientation `o`, used to compute the integration current.
  let b₀ := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  set b := b₀.adjustToOrientation o
  rw [← b₀.orientation_adjustToOrientation o] at hc ⊢
  have hμ : (μHE[k + 1] : Measure V) = volume := by
    rw [← hV]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hθ : LocallyIntegrableOn (c • (1 : V → ℝ)) Ω μHE[k + 1] := by
    rw [hμ]
    exact ((locallyIntegrable_const 1).locallyIntegrableOn _).smul c
  -- The constant multiplicity `c` is an integer at almost every point of `Ω`.
  rw [hc, b.integrationCurrent_eq_frameCurrent, ← frameCurrent_smul] at hT
  have hae := (ae_restrict_iff' Ω.isOpen.measurableSet).2
    (hT.ae_exists_eq_intCast hθ measurable_const fun _ _ ↦ b.orthonormal)
  have : (ae ((μHE[k + 1] : Measure V).restrict Ω)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, hμ]
    exact (Ω.isOpen.measure_pos volume hΩ.nonempty).ne'
  obtain ⟨x, m, hm⟩ := hae.exists
  obtain rfl : c = m := by simpa using hm
  exact ⟨m, hc.trans (Int.cast_smul_eq_zsmul ℝ m (b.toBasis.orientation.integrationCurrent Ω))⟩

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
