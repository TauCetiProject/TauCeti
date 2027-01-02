/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Decoupling
import TauCeti.Probability.IdentDistrib.Product
import TauCeti.Probability.Martingale.Difference.Independent
import TauCeti.Probability.Martingale.Difference.Product

/-!
# Decoupling independent increments with coefficients using both pasts

Let two finite almost-everywhere adapted sequences on independent finite measure spaces
have the same increment laws. Each increment is centered and independent of its preceding
conditioning level. Applying a predictable operator field, allowed to depend on both pasts,
to either copy gives sums whose Lᵖ seminorms compare in both directions with the real-sign
UMD constant of the output space. The input space needs no UMD property.

Fixed-vector evaluations of the operator field need only be a.e. strongly measurable for
the joint past and essentially bounded in the strong-operator sense. Both exceptional
sets may depend on the input vector. No standard Borel structure on the sample spaces,
separability of the Banach spaces, or operator-norm measurability is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.4.1–4.4.3, pp. 319–321.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 Ω Ω' E Y : Type*} [NormedField 𝕜]
  {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
  [CompleteSpace Y]
  {F : Filtration ℕ m} {G : Filtration ℕ m'} {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

/-- A UMD bound on the output space gives decoupling of independent centered increments
on two finite measure spaces, with operator coefficients predictable for both pasts.
The increment laws must agree between the two spaces; the spaces and filtrations may
differ. The constant is retained in both directions. -/
theorem CubeBound.eLpNorm_sum_clm_apply_prod_le_of_indep
    (hC : CubeBound ℝ Y p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (d : Fin n → Ω → E) (e : Fin n → Ω' → E)
    (hd : ∀ i, AEStronglyMeasurable[F (i.val + 1)] (d i) μ)
    (he : ∀ i, AEStronglyMeasurable[G (i.val + 1)] (e i) ν)
    (hL : ∀ i, MemLp (d i) p μ)
    (hzero : ∀ i, ∫ ω, d i ω ∂μ = 0)
    (hind : ∀ i, Indep (MeasurableSpace.comap (d i) inferInstance) (F i.val) μ)
    (hind' : ∀ i, Indep (MeasurableSpace.comap (e i) inferInstance) (G i.val) ν)
    (hlaw : ∀ i, IdentDistrib (d i) (e i) μ ν)
    (A : Fin n → Ω × Ω' → E →L[𝕜] Y)
    (hA : ∀ i x, AEStronglyMeasurable[(F i.val).prod (G i.val)] (fun ω ↦ A i ω x) (μ.prod ν))
    (hK : ∀ i, ∃ K : ℝ, ∀ x, ∀ᵐ ω ∂μ.prod ν, ‖A i ω x‖ ≤ K * ‖x‖) :
    eLpNorm (fun ω ↦ ∑ i, A i ω (d i ω.1)) p (μ.prod ν) ≤
        C * eLpNorm (fun ω ↦ ∑ i, A i ω (e i ω.2)) p (μ.prod ν) ∧
      eLpNorm (fun ω ↦ ∑ i, A i ω (e i ω.2)) p (μ.prod ν) ≤
        C * eLpNorm (fun ω ↦ ∑ i, A i ω (d i ω.1)) p (μ.prod ν) := by
  let H := F.comap (@measurable_fst Ω Ω' m m') ⊔ G.comap measurable_snd
  have hlevel (j : ℕ) : H j = (F j).prod (G j) := by
    rw [Filtration.coeFn_sup, Pi.sup_apply, Filtration.comap_apply, Filtration.comap_apply]
    rfl
  have hD : LpDifferences (μ.prod ν) H p (fun i z ↦ d i z.1) :=
    (lpDifferences_of_indep hp d hd hL hzero hind).prod_fst G
  have hE : LpDifferences (μ.prod ν) H p (fun i z ↦ e i z.2) :=
    (lpDifferences_of_indep hp e he (fun i ↦ (hlaw i).memLp_snd (hL i))
      (fun i ↦ (hlaw i).integral_eq.symm.trans (hzero i)) hind').prod_snd F
  have hswap (i : Fin n) : CondIdentDistrib (H i.val)
      (fun ω : Ω × Ω' ↦ (d i ω.1, e i ω.2))
      (fun ω ↦ (e i ω.2, d i ω.1)) (μ.prod ν) := by
    rw [hlevel]
    exact (hlaw i).condIdentDistrib_prod_swap (F.le i) (G.le i) (hind i) (hind' i)
  let B (i : Fin n) (ω : Ω × Ω') : E →L[ℝ] Y :=
    (A i ω : E →+ Y).toRealLinearMap (A i ω).continuous
  have horbit (i : Fin n) (x : E) :
      AEStronglyMeasurable[H i.val] (fun ω ↦ B i ω x) (μ.prod ν) := by
    rw [hlevel]
    simpa only [B, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass] using hA i x
  have hbound (i : Fin n) : ∃ K : ℝ, ∀ x, ∀ᵐ ω ∂μ.prod ν, ‖B i ω x‖ ≤ K * ‖x‖ := by
    simpa only [B, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass] using hK i
  have hright := hC.eLpNorm_sum_clm_apply_le_of_exchangeable (A := B)
    hD hE hswap horbit hbound hp hptop
  have hleft := hC.eLpNorm_sum_clm_apply_le_of_exchangeable (A := B)
    hE hD (fun i ↦ (hswap i).symm) horbit hbound hp hptop
  simpa only [B, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass] using
    And.intro hleft hright

end TauCeti.UMD
