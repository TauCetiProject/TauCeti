/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.Probability.Distributions.Gibbs.Entropy

import TauCeti.Algebra.Order.Field.Basic
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Boltzmann

/-!
# Talagrand's transport inequality for Gibbs laws

`wassersteinEDist_sq_le_klDiv_gibbsMeasure` bounds squared quadratic Wasserstein distance
by `2 / κ` times relative entropy for a `κ`-strongly convex potential with `κ > 0`.
We follow the displacement convexity argument of Gozlan and Léonard, *Transport inequalities.
A survey*, arXiv:1003.3852v1, Corollary 7.2, without assuming smoothness of the potential.

For either sign of the curvature bound, a second moment and finite relative entropy suffice
for the change of reference in `StrongConvexOn.klDiv_map_smul_add_smul_gradient_gibbsMeasure_le`.
The conclusion in `EReal` also certifies finiteness at the interpolated law.
-/

public section

open MeasureTheory InformationTheory Set TauCeti
open scoped ENNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : E → ℝ} {κ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]

variable {μ : Measure E} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] in
/-- Displacement convexity of relative entropy against a Gibbs law along a convex gradient.
The modulus may have either sign. The remainder uses the actual squared displacement of the
graph plan, so an optimal map gives the squared Wasserstein distance. -/
theorem StrongConvexOn.klDiv_map_smul_add_smul_gradient_gibbsMeasure_le
    (hV : StrongConvexOn univ κ V)
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν)
    (hk : klDiv μ (gibbsMeasure V) ≠ ∞) (hl : klDiv ν (gibbsMeasure V) ≠ ∞)
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hD : ∀ᵐ x ∂μ, x ∈ interior {x | f x ≠ ⊤})
    (hT : ProbabilityTheory.HasLaw (∇ fun x ↦ (f x).toReal) ν μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let T := ∇ fun x ↦ (f x).toReal
    (klDiv (μ.map fun x ↦ (1 - t) • x + t • T x) (gibbsMeasure V) : EReal) ≤
      ((1 - t) * (klDiv μ (gibbsMeasure V)).toReal + t * (klDiv ν (gibbsMeasure V)).toReal -
        κ / 2 * t * (1 - t) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂graphPlan T μ : ℝ) := by
  intro T
  have := hT.isProbabilityMeasure_iff.mp inferInstance
  have hZ := integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top hk
  have hi := hV.integrable_of_hasFiniteMoment_of_klDiv_gibbsMeasure_ne_top hμ hk
  have hj := hV.integrable_of_hasFiniteMoment_of_klDiv_gibbsMeasure_ne_top hν hl
  have hmap : AEMeasurable (fun x ↦ (1 - t) • x + t • T x) μ :=
    (aemeasurable_id.const_smul _).add (hT.aemeasurable.const_smul _)
  have := (Measure.isProbabilityMeasure_map_iff hmap).2 inferInstance
  have h₀ := hi.boltzmannEntropy_eq_toReal_klDiv_gibbsMeasure_sub hk
  have h₁ := hj.boltzmannEntropy_eq_toReal_klDiv_gibbsMeasure_sub hl
  have hac := (klDiv_ne_top_iff.1 hk).1.trans (gibbsMeasure_absolutelyContinuous V)
  have hb := (volume : Measure E).boltzmannEntropy_map_smul_add_smul_gradient_le
    hf hbot hac hD
    (by rw [h₀]; exact EReal.coe_ne_bot _)
    (by rw [hT.map_eq, h₁]; exact EReal.coe_ne_bot _) ht
  rw [hT.map_eq, h₀, h₁] at hb
  have hp := hV.integrable_and_integral_map_smul_add_smul_le hμ hν hi hj
    (isCoupling_graphPlan hT) ht
  rw [map_graphPlan hT.aemeasurable (by fun_prop)] at hp
  obtain ⟨hρ, hu⟩ := hp
  rw [hZ.klDiv_gibbsMeasure_eq_boltzmannEntropy_add hρ]
  refine (add_le_add_left hb _).trans ?_
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [hu]

namespace TauCeti

/-- **Talagrand's transport inequality** for a strongly convex Gibbs law
(Gozlan and Léonard, *Transport inequalities. A survey*, Corollary 7.2).
No differentiability of the potential or moment hypothesis on the comparison law is needed. -/
theorem wassersteinEDist_sq_le_klDiv_gibbsMeasure (hκ : 0 < κ) (hV : StrongConvexOn univ κ V)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    wassersteinEDist 2 ν (gibbsMeasure V) ^ 2 ≤
      ENNReal.ofReal (2 / κ) * klDiv ν (gibbsMeasure V) := by
  by_cases hk : klDiv ν (gibbsMeasure V) = ∞
  · rw [hk, ENNReal.mul_top (by positivity)]
    exact le_top
  have := hV.isProbabilityMeasure_gibbsMeasure hκ
  have hself : klDiv (gibbsMeasure V) (gibbsMeasure V) ≠ ∞ := by simp
  have hμ := hV.hasFiniteMoment_two_of_klDiv_gibbsMeasure_ne_top hκ hself
  have hν := hV.hasFiniteMoment_two_of_klDiv_gibbsMeasure_ne_top hκ hk
  let M : WassersteinSpace 2 E := WassersteinSpace.mk ⟨gibbsMeasure V, inferInstance⟩ hμ
  let N : WassersteinSpace 2 E := WassersteinSpace.mk ⟨ν, inferInstance⟩ hν
  have hM : ((M : ProbabilityMeasure E) : Measure E) = gibbsMeasure V :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  have hN : ((N : ProbabilityMeasure E) : Measure E) = ν :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  -- Use the same laws for Brenier’s theorem and the metric cost identity.
  have hfin := transportCost_norm_sub_sq_div_two_ne_top M N
  simp only [hM, hN] at hfin
  obtain ⟨f, hf, -, hb, hd, hT, hπ, -⟩ := exists_isKantorovichOptimalTransportMap_gradient
    (gibbsMeasure_absolutelyContinuous V) hfin
  have ho := isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two ((hπ _).2 rfl)
  have hc := WassersteinSpace.dist_sq_eq_integral (ν₀ := M) (ν₁ := N) (π := graphPlan
    (∇ fun x ↦ (f x).toReal) (gibbsMeasure V)) (by
      simpa only [hM, hN] using ho)
  have he := WassersteinSpace.edist_def M N
  rw [edist_dist] at he
  simp only [hM, hN] at he
  rw [wassersteinEDist_comm measurable_edist, ← he, ← ENNReal.ofReal_pow dist_nonneg,
    ← ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  suffices κ / 2 * dist M N ^ 2 ≤ (klDiv ν (gibbsMeasure V)).toReal by linarith only [this]
  rw [hc, ← zero_add (κ / 2 * _)]
  apply add_le_of_le_affine_sub
  intro t ht
  have hu := hV.klDiv_map_smul_add_smul_gradient_gibbsMeasure_le
    hμ hν hself hk hf hb
    (hd.mono fun _ hx ↦ mem_interior_iff_mem_nhds.mpr hx.1) hT.toHasLaw (Ioo_subset_Icc_self ht)
  have hp := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hu)
  simp only [klDiv_self, ENNReal.toReal_zero] at hp
  linarith only [hp]

end TauCeti
