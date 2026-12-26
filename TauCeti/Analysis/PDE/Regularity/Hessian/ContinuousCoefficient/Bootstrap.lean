/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Regularity
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.PDE.Regularity.Hessian.Bootstrap
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Interior Sobolev regularity for strong solutions

For continuous, elliptic principal coefficients, a strong solution gains integrability
locally up to the exponent of the forcing. The interior gain near a point assumes that the value
and the first derivative already have the larger exponent
(`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn`); the bootstrap
`TauCeti.PDE.exists_wkp_value_ae_eq_and_ae_eq_of_forall_interior_gain` removes that assumption and
gives native Sobolev representatives on relatively compact open subdomains.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
variable {Ω : Opens E} {a : E → E →L[ℝ] E} {f : E → ℝ}
variable {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]

/-- A local `W^{2,p}` strong solution, for `1 < p`, of a continuous elliptic equation has a
`W^{2,q}` representative on every relatively compact open subdomain when the forcing is
locally in `L^q`. -/
theorem strongSolution_interiorW2pUpgrade
    (hp : 1 < p)
    (ha : ContinuousOn a Ω) (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (hf : MemLpLoc (q : ℝ≥0∞) (Ω : Set E) f volume) {u : E → ℝ}
    (hu : ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp (volume : Measure E) V (p : ℝ≥0∞) 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] u ∧
        ∀ᵐ y ∂volume.restrict V,
          LinearMap.trace ℝ E ((a y).comp (Wkp.iteratedGradient 1 v y)) = f y)
    {U : Opens E} (hUc : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Ω) :
    ∃ v : Wkp (volume : Measure E) U (q : ℝ≥0∞) 2,
      (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict U] u := by
  obtain ⟨v, hv, -⟩ := PDE.exists_wkp_value_ae_eq_and_ae_eq_of_forall_interior_gain
    (A := a) (b := 0) (c := 0) ENNReal.coe_ne_top
    (fun t _ hpt htq V hVΩ w g hg hw hgw heq x hx ↦ by
      obtain ⟨ρ, hρ, hρV, v, hv, -⟩ :=
        exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn
          (ENNReal.one_lt_coe_iff.2 hp) ENNReal.coe_ne_top
          ((ENNReal.one_lt_coe_iff.2 hp).trans_le hpt)
          (htq.trans_lt ENNReal.coe_lt_top).ne (ha.mono hVΩ) (fun y hy ↦ hell y (hVΩ hy)) w hg hw
          hgw (heq.mono fun y hy ↦ (traceCLM_apply _).symm.trans hy) hx
      exact ⟨⟨ball x ρ, isOpen_ball⟩, mem_ball_self hρ, hρV, v, hv⟩)
    memLpLoc_zero memLpLoc_zero hf
    (fun x hx ↦ (hu x hx).imp fun V hV ↦ ⟨hV.1, hV.2.imp fun v hv ↦ ⟨hv.1, hv.2.mono fun y hy ↦ by
      simpa using hy⟩⟩) hUc hUΩ
  exact ⟨v, hv⟩

/-- A strong solution of a pointwise elliptic equation with continuous principal coefficients
and locally `L^q` data belongs to `W^{2,q}` on every relatively compact open subdomain. The weak
Hessian on the subdomain agrees almost everywhere with the original weak Hessian. -/
theorem exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn_of_memLpLoc
    (hp : 1 < p)
    (ha : ContinuousOn a Ω) (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure E) Ω (p : ℝ≥0∞) 2)
    (hf : MemLpLoc (q : ℝ≥0∞) (Ω : Set E) f volume)
    (heq : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 u x)) = f x)
    {U : Opens E} (hUc : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Ω) :
    ∃ v : Wkp (volume : Measure E) U (q : ℝ≥0∞) 2,
      (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict U] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : E → E →L[ℝ] E) =ᵐ[volume.restrict U]
        Wkp.iteratedGradient 1 u := by
  obtain ⟨v, hv⟩ := strongSolution_interiorW2pUpgrade hp ha hell hf
    (fun x hx ↦ ⟨Ω, hx, u, .rfl, heq⟩) hUc hUΩ
  exact ⟨v, hv, (Wkp.iteratedGradient_restrictL_ae le_rfl 1 v).symm.trans
    (Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq le_rfl (subset_closure.trans hUΩ) 1 hv)⟩

end TauCeti
