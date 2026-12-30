/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.Energy
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Exchange

/-!
# The exchange of the inputs of a recentred Floer pair of pants

The exchange `z ↦ 1 - z` of the two inputs of the pair of pants `S = ℂ ∖ {0, 1}` compares the
pair-of-pants product of `a` and `b` with that of `b` and `a`. It is holomorphic, moves the centre
of the output end from `c` to `1 - c`, and turns this end by half a period. This file proves that it
carries the Floer pairs of pants in a manifold whose output end is recentred at `c`
(`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`) to those recentred at `1 - c`, for the
exchanged perturbation and almost complex structure, and that it preserves their classes relative to
caps of the asymptotic orbits. The output orbit and its cap are rotated by half a period. So the
exchange matches, class by class, the solutions recentred at `c` with those recentred at `1 - c` for
the exchanged data. For `c = 1` the former are the solutions for the last member of the
input-exchange family, and the latter those which the product with exchanged inputs counts. The
comparison of the members `c = 0` and `c = 1` of the family is not treated here.

The exchanged perturbation is the pullback `K'(w) = -K(1 - w)`, since the exchange has derivative
`-1`, and the exchanged almost complex structure is `J'(z) = J(1 - z)`. The input-exchange family is
of this form at `c = 1` (`TauCeti.Floer.exchangePerturbation_one`).

## Main results

* `TauCeti.SmoothTwoForm.isRecenteredFloerPairOfPants_comp_const_sub_iff`: `z ↦ u (1 - z)` is a
  Floer pair of pants recentred at `1 - c` for the exchanged data exactly when `u` is one recentred
  at `c`.
* `TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants.productClass_exchange`: the two have the same
  class.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section Solutions

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {c c' : ℝ} {K K' : ℂ → M → ℂ →L[ℝ] ℝ}
  {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x x' : Puncture → ℝ → M}
  {u : ℝ × ℝ → M}

/-- The exchange carries Floer pairs of pants recentred at `c` to ones recentred at `c' = 1 - c`.
The asymptotic loops of the two are symmetric in this statement, so it also applies to the
inverse. -/
private theorem IsRecenteredFloerPairOfPants.comp_const_sub (hc : c + c' = 1)
    (hu : IsRecenteredFloerPairOfPants ω c K J x u)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z))
    (h₀ : x' .zero = x .one) (h₁ : x' .one = x .zero) (h : ∀ t, x' .inf t = x .inf (t + 1 / 2)) :
    IsRecenteredFloerPairOfPants ω c' K' J' x' fun z ↦ u ((1, 0) - z) := by
  have hS {z : ℝ × ℝ} : (1, 0) - z ∈ thricePuncturedSphereReal ↔ z ∈ thricePuncturedSphereReal :=
    const_sub_mem_thricePuncturedSphereReal_iff z
  have hpre : (fun z : ℝ × ℝ ↦ (1, 0) - z) ⁻¹' thricePuncturedSphereReal =
      thricePuncturedSphereReal := Set.ext fun _ ↦ hS
  have hKv (v : ℂ) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
      (fun y ↦ K' (equivRealProdCLM.symm z) y v) =
        -fun y ↦ K (equivRealProdCLM.symm ((1, 0) - z)) y v := by
    funext y
    simp [hK z hz y, Complex.equivRealProdCLM_symm_prodMk_zero_sub]
  refine ⟨hu.contMDiffOn_one.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
    fun z ↦ hS.2, fun z hz ↦ ?_, ?_, fun q hq t ↦ ?_, fun t ↦ ?_⟩
  · rw [hJ z hz]
    exact (ω.isComplexLinearMap_perturbedMFDeriv_comp_const_sub_iff u (1, 0) z _
      (Ks := fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (Kt := fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (hKv 1 hz)
      (hKv Complex.I hz)).2 (hu.isComplexLinearMap _ (hS.2 hz))
  · have hσ := Measure.measurePreserving_sub_left volume ((1, 0) : ℝ × ℝ)
    have h := (hσ.integrableOn_comp_preimage
      (MeasurableEquiv.subLeft ((1, 0) : ℝ × ℝ)).measurableEmbedding).2 hu.integrableOn
    rw [hpre] at h
    exact h.congr_fun (fun z hz ↦ (ω.floerEnergyDensity_comp_const_sub u (1, 0) z (hKv 1 hz)
      (hKv Complex.I hz)).symm) isOpen_thricePuncturedSphereReal.measurableSet
  · cases q
    · rw [h₀]
      exact (hu.tendsto_input .one (by decide) t).congr fun z ↦ by
        simp only [comp_apply, const_sub_endChart_zero]
    · rw [h₁]
      exact (hu.tendsto_input .zero (by decide) t).congr fun z ↦ by
        simp only [comp_apply, const_sub_endChart_one]
    · exact absurd rfl hq
  · -- The exchange turns the output end by half a period and moves its centre to `c'`.
    rw [h]
    refine ((hu.tendsto_output (t + 1 / 2)).comp (tendsto_id.prodMap
      ((continuous_add_const (1 / 2)).tendsto t))).congr fun z ↦ congrArg u ?_
    obtain rfl : c' = 1 - c := by linarith
    exact (const_sub_endChart_inf_add c z.1 z.2).symm

/-- **The exchange of the inputs is a bijection on recentred Floer pairs of pants.** Let `K'` and
`J'` be the pullbacks of `K` and `J` under the exchange `z ↦ 1 - z`, that is `K'(w) = -K(1 - w)` and
`J'(z) = J(1 - z)` on the pair of pants. Then `z ↦ u (1 - z)` is a Floer pair of pants for `K'` and
`J'`, recentred at `1 - c`, exactly when `u` is one for `K` and `J`, recentred at `c`. Its
asymptotic loops are those of `u` with exchanged inputs, and the output loop, of period one, rotated
by half a period (`TauCeti.Floer.exchangeEndData`). -/
theorem isRecenteredFloerPairOfPants_comp_const_sub_iff
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      K' (equivRealProdCLM.symm z) y = -K (1 - equivRealProdCLM.symm z) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, J' z = J ((1, 0) - z)) (hx : Periodic (x .inf) 1) :
    IsRecenteredFloerPairOfPants ω (1 - c) K' J' (exchangeEndData x) (fun z ↦ u ((1, 0) - z)) ↔
      IsRecenteredFloerPairOfPants ω c K J x u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.comp_const_sub (add_sub_cancel c 1) hK hJ
    (exchangeEndData_zero x) (exchangeEndData_one x) fun t ↦ by rw [exchangeEndData_inf]⟩
  have hS (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    (const_sub_mem_thricePuncturedSphereReal_iff z).2 hz
  have h := hu.comp_const_sub (K' := K) (J' := J) (x' := x) (sub_add_cancel 1 c)
    (fun z hz y ↦ by
      have := hK _ (hS z hz) y
      rw [Complex.equivRealProdCLM_symm_prodMk_zero_sub, Complex.ofReal_one, sub_sub_cancel] at this
      rw [this, neg_neg])
    (fun z hz ↦ by rw [hJ _ (hS z hz), sub_sub_cancel]) (exchangeEndData_one x).symm
    (exchangeEndData_zero x).symm fun t ↦ by
      simp only [exchangeEndData_inf]
      rw [add_assoc, add_halves, hx]
  simpa only [sub_sub_cancel] using h

end Solutions

namespace IsRecenteredFloerPairOfPants

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {c : ℝ} {K K' : ℂ → M → ℂ →L[ℝ] ℝ}
  {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {X X' : Puncture → ℝ → (x : M) → TangentSpace I x}
  {x : ∀ q, contractiblePeriodicSolutions (X q) 1}
  {x' : ∀ q, contractiblePeriodicSolutions (X' q) 1}

/-- **The exchange of the inputs preserves the class of a recentred Floer pair of pants.** Let
`0 ≤ c ≤ 1`, and let `u` be a Floer pair of pants recentred at `c` whose asymptotic loops are
contractible orbits `x_q`, with cap classes `κ_q`. The exchanged pair of pants `z ↦ u (1 - z)`,
recentred at `1 - c`, has as asymptotic loops the exchanged orbits
(`TauCeti.Floer.exchangeEndData`). Its class relative to the exchanged cap classes
(`TauCeti.Floer.OrbitCapClass.exchange`) is the class of `u` relative to the `κ_q`. The exchanged
map is a Floer pair of pants for the exchanged data by
`TauCeti.SmoothTwoForm.isRecenteredFloerPairOfPants_comp_const_sub_iff`. -/
theorem productClass_exchange
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : c ∈ Icc 0 1)
    (hu' : IsRecenteredFloerPairOfPants σ (1 - c) K' J' (fun q ↦ (x' q).val)
      fun z ↦ u ((1, 0) - z))
    (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu'.productClass (abs_le.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩)
        (OrbitCapClass.exchange hx κ) =
      hu.productClass (abs_le.2 ⟨by linarith [hc.1], hc.2⟩) κ := by
  rw [productClass_eq_pairOfPantsClass, productClass_eq_pairOfPantsClass]
  exact pairOfPantsClass_exchange hu.contMDiffOn_one.continuousOn hc _ _ _ _ _ _ hx κ

end IsRecenteredFloerPairOfPants

end TauCeti.SmoothTwoForm
