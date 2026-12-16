/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Constancy.Current
public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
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
Testing against the forms `g • det_b` for scalar tests `g` gives `∫ g (m - c) = 0` for every
such test on `Ω`, so `m = c` almost everywhere on `Ω`; as `Ω` has positive measure, `c` is an
integer.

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
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ V = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  have hμ := (Fact.out : finrank ℝ V = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := V))
  have hf : LocallyIntegrableOn (fun x ↦ (m x : ℝ) - c) Ω volume :=
    hm.sub ((locallyIntegrable_const c).locallyIntegrableOn _)
  -- Testing against g • det_b compares the signed integer weight directly with c.
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf
    fun g hg hgc hgΩ ↦ by
      set ω : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
        b.toBasis.testTopFormEquiv.symm ⟨g, hg, hgc, hgΩ⟩
      have hωb (x : V) : ω x b = g x := by
        rw [← b.coe_toBasis]
        exact Basis.testTopFormEquiv_symm_apply_self _ _ x
      have h1 := congrArg (fun T ↦ T ω) h
      rw [hTm, o.weightedIntegrationCurrent_apply hm, smul_apply, smul_eq_mul,
        o.integrationCurrent_apply_eq_integral_volume b hb] at h1
      have hint1 : Integrable (fun x ↦ (m x : ℝ) * ω x b) volume :=
        hμ ▸ integrable_frameCurrent_integrand (hμ ▸ hm) measurable_const
          (fun _ _ ↦ b.orthonormal) ω
      have hint2 : Integrable (fun x ↦ ω x b) volume := by
        simpa only [hωb] using hg.continuous.integrable_of_hasCompactSupport hgc
      calc ∫ x, g x • ((m x : ℝ) - c) = ∫ x, ((m x : ℝ) * ω x b - c * ω x b) :=
            integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hωb, smul_eq_mul]; ring)
        _ = 0 := by
          rw [integral_sub hint1 (hint2.const_mul c), integral_const_mul, h1, sub_self]
  have hpos : volume.restrict (Ω : Set V) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Ω.isOpen.measure_pos volume hΩ).ne'
  have : (ae (volume.restrict (Ω : Set V))).NeBot := ae_neBot.2 hpos
  obtain ⟨x, hx⟩ := ((ae_restrict_iff' Ω.isOpen.measurableSet).2 hzero).exists
  exact ⟨m x, (sub_eq_zero.1 hx).symm⟩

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
