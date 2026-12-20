/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Measures on `L^p` products

Over a one-element index type `ι`, reading off the unique coordinate and including it back with
`PiLp.single` are inverse to each other. So every measure on `PiLp p (fun _ : ι => X)` is the
image of its law on the unique coordinate under `PiLp.single p default`. This reduces a
one-dimensional identification of a law on `PiLp p (fun _ : ι => X)` (e.g. `EuclideanSpace ℝ ι`)
to its coordinate marginal.

On a finite product of finite-dimensional real Hausdorff topological vector spaces, the points `x`
with a prescribed coordinate `x j = a` in a nontrivial factor form a translate of a proper
subspace, the kernel of the `j`-th projection, hence a null set for every additive Haar measure,
for every exponent `p`.

## Main results

* `PiLp.map_single_map_eval`: over a one-element index type, a measure is the image of its
  coordinate law under `PiLp.single p default`.
* `PiLp.addHaar_setOf_apply_eq_eq_zero`: a coordinate hyperplane `{x | x j = a}` in a nontrivial
  factor is null for every additive Haar measure.
* `PiLp.measurePreserving_apply_map_toLp_pi`: the `i`-th coordinate pushes a product of
  probability measures, transported to `PiLp p β`, to its `i`-th factor.
* `MeasureTheory.Measure.eLpNorm_ofReal_norm_toLp_smul`: for scalar coordinates `ξ i`
  with one marginal law `ν`, the `Lᵖ` norm of the `ℓᵖ` norm of `(ξ i • x i)` is `‖ξ‖ₚ ‖x‖ₚ`,
  for every exponent including the essential supremum;
  `MeasureTheory.Measure.lintegral_ofReal_norm_toLp_smul_rpow` is the `p`-th moment form.
-/

public section

open MeasureTheory

open scoped ENNReal

namespace PiLp

variable {p : ℝ≥0∞} {ι : Type*} {β : ι → Type*}

/-- **A measure on a one-coordinate `L^p` product is determined by its coordinate law.** Over a
one-element index type, pushing a measure forward to the unique coordinate and back along
`PiLp.single p default` returns the measure. -/
theorem map_single_map_eval {X : Type*} [DecidableEq ι] [Unique ι] [MeasurableSpace X] [Zero X]
    (μ : Measure (PiLp p fun _ : ι => X)) :
    (μ.map fun x => x default).map (single p default) = μ := by
  have hcomp : single p (default : ι) ∘ (fun x : PiLp p (fun _ : ι => X) => x default) = id := by
    funext x
    ext i
    obtain rfl := Unique.eq_default i
    simp
  rw [Measure.map_map (measurable_single default) (by fun_prop), hcomp, Measure.map_id]

/-- The `i`-th coordinate of a finite `L^p` product pushes the image under `WithLp.toLp p` of a
product of probability measures forward to the `i`-th factor measure. -/
theorem measurePreserving_apply_map_toLp_pi [Fintype ι] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun x : PiLp p β ↦ x i) ((Measure.pi μ).map (WithLp.toLp p)) (μ i) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_map (by fun_prop) (WithLp.measurable_toLp p _)]
  exact (measurePreserving_eval μ i).map_eq

/-- On a finite product of finite-dimensional real Hausdorff topological vector spaces, the
coordinate hyperplane `{x | x j = a}` in a nontrivial factor `β j` is null for every additive Haar
measure.

Holds for every exponent `p`; no `Fact (1 ≤ p)` is assumed. -/
theorem addHaar_setOf_apply_eq_eq_zero [Finite ι]
    [∀ i, AddCommGroup (β i)] [∀ i, Module ℝ (β i)] [∀ i, TopologicalSpace (β i)]
    [∀ i, ContinuousAdd (β i)] [∀ i, ContinuousSMul ℝ (β i)] [∀ i, T0Space (β i)]
    [∀ i, FiniteDimensional ℝ (β i)]
    [MeasurableSpace (PiLp p β)] [BorelSpace (PiLp p β)] (μ : Measure (PiLp p β))
    [μ.IsAddHaarMeasure] (j : ι) [Nontrivial (β j)] (a : β j) :
    μ {x : PiLp p β | x j = a} = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- Negation is scalar multiplication by `-1`, so each factor is a topological additive group.
  have (i : ι) : IsTopologicalAddGroup (β i) :=
    { toContinuousNeg := ContinuousNeg.of_continuousConstSMul ℝ (β i) }
  -- Without `Fact (1 ≤ p)` there is no normed structure on `PiLp p β`, so we move to `Fin n → ℝ`
  -- along a continuous linear equivalence `e`: `PiLp.continuousLinearEquiv` followed by the
  -- coordinates `g` in a basis of `Π i, β i`. The additive Haar measure `μ.map e` is found by
  -- `ContinuousLinearEquiv.isAddHaarMeasure_map`.
  let g : (Π i, β i) ≃L[ℝ] (Fin (Module.finrank ℝ (Π i, β i)) → ℝ) :=
    (Module.finBasis ℝ (Π i, β i)).equivFun.toContinuousLinearEquiv
  let e := (PiLp.continuousLinearEquiv p ℝ β).trans g
  -- Read through `g`, the hyperplane is a translate of the kernel of the `j`-th coordinate `L`.
  let L := (LinearMap.proj j : (Π i, β i) →ₗ[ℝ] β j) ∘ₗ g.symm.toLinearMap
  have hL : LinearMap.ker L ≠ ⊤ := by
    obtain ⟨b, hb⟩ := exists_ne (0 : β j)
    rw [Ne, LinearMap.ker_eq_top]
    exact fun h ↦ hb (by simpa [L] using LinearMap.congr_fun h (g (Pi.single j b)))
  have hset : {x : PiLp p β | x j = a} =
      e ⁻¹' ((· + -g (Pi.single j a)) ⁻¹' LinearMap.ker L) := by
    have hLe (z : PiLp p β) : L (e z) = z j := by simp [L, e]
    have hLg : L (g (Pi.single j a)) = a := by simp [L]
    ext x
    simp [hLe, hLg, add_neg_eq_zero]
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [hset, ← he.map_apply, measure_preimage_add_right]
  exact Measure.addHaar_submodule _ _ hL

end PiLp

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} {ρ : Measure (ι → 𝕜)} [IsProbabilityMeasure ρ]

/-- The `p`-th moment of the finite `ℓᵖ` norm of `(ξ i • x i)`, for coordinates `ξ i`
with common marginal law `ν`, is the `p`-th moment of `ν` times the `p`-th power of the `ℓᵖ` norm of
`x`. The identity is informative for `0 < p < ∞`; for `p = 0` and `p = ∞` both sides are one,
since `p.toReal = 0`. -/
theorem lintegral_ofReal_norm_toLp_smul_rpow
    (hρ : ∀ i, MeasurePreserving (Function.eval i) ρ ν) (p : ℝ≥0∞) (x : ι → E) :
    ∫⁻ z, ENNReal.ofReal ‖WithLp.toLp p (z • x)‖ ^ p.toReal ∂ρ =
      eLpNorm id p ν ^ p.toReal * ENNReal.ofReal ‖WithLp.toLp p x‖ ^ p.toReal := by
  rcases eq_or_ne p.toReal 0 with h | h
  · simp [h]
  have hp₀ : p ≠ 0 := fun hp ↦ h (by simp [hp])
  have hp : p ≠ ∞ := fun hp ↦ h (by simp [hp])
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hsum (y : ι → E) : ENNReal.ofReal ‖WithLp.toLp p y‖ ^ p.toReal =
      ∑ i, ‖y i‖ₑ ^ p.toReal := by
    rw [ENNReal.ofReal_rpow_of_nonneg (PiLp.norm_nonneg' (WithLp.toLp p y)) hp'.le,
      PiLp.norm_rpow_eq_sum hp', ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (y i)) hp'.le, ofReal_norm]
  simp_rw [hsum, Pi.smul_apply', eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp'.le,
    Finset.mul_sum]
  rw [lintegral_finsetSum _ fun i _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_mul_const _ (by fun_prop), (hρ i).lintegral_comp
      (f := fun c : 𝕜 ↦ ‖c‖ₑ ^ p.toReal) (by fun_prop)]
  exact congrArg (· * ‖x i‖ₑ ^ p.toReal)
    (lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hp aestronglyMeasurable_id)

omit [IsProbabilityMeasure ρ] in
/-- The essential-supremum case of the common-marginal moment identity, using the
finite-sum `Lᵖ` identity at the essential-supremum endpoint. -/
private theorem eLpNorm_ofReal_norm_toLp_smul_top
    (hρ : ∀ i, MeasurePreserving (Function.eval i) ρ ν) (x : ι → E) :
    eLpNorm (fun z : ι → 𝕜 ↦ ENNReal.ofReal ‖WithLp.toLp ∞ (z • x)‖) ∞ ρ =
      eLpNorm id ∞ ν * ENNReal.ofReal ‖WithLp.toLp ∞ x‖ := by
  let : MeasurableSpace ι := ⊤
  have hcoord (i : ι) : eLpNorm (fun z : ι → 𝕜 ↦ z i • x i) ∞ ρ =
      eLpNorm id ∞ ν * ‖x i‖ₑ := by
    rw [((measurable_pi_apply i).aestronglyMeasurable).eLpNorm_smul_const]
    exact congrArg (· * ‖x i‖ₑ)
      (eLpNorm_comp_measurePreserving aestronglyMeasurable_id (hρ i))
  simp_rw [ofReal_norm]
  rw [eLpNorm_eNorm _ (by fun_prop),
    ← eLpNorm_count_eLpNorm_eval_piLp (fun z : ι → 𝕜 ↦ WithLp.toLp ∞ (z • x))]
  simp only [Pi.smul_apply', hcoord]
  rw [eLpNorm_const_mul_ennreal (.of_discrete : AEStronglyMeasurable (fun i ↦ ‖x i‖ₑ) _),
    eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp]

/-- The `Lᵖ` norm of the finite `ℓᵖ` norm of `(ξ i • x i)`, for coordinates `ξ i` of
a common marginal law `ν`, is the `Lᵖ` norm of `ν` times the `ℓᵖ` norm of `x`. This holds for every
exponent, including `p = ∞`, where both sides are essential suprema. -/
theorem eLpNorm_ofReal_norm_toLp_smul
    (hρ : ∀ i, MeasurePreserving (Function.eval i) ρ ν) (p : ℝ≥0∞) (x : ι → E) :
    eLpNorm (fun z : ι → 𝕜 ↦ ENNReal.ofReal ‖WithLp.toLp p (z • x)‖) p ρ =
      eLpNorm id p ν * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  have hm := measurable_ofReal_norm_toLp_smul (𝕜 := 𝕜) p x
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero hm.aestronglyMeasurable,
      eLpNorm_exponent_zero aestronglyMeasurable_id, zero_mul]
  rcases eq_or_ne p ∞ with rfl | hp
  · exact eLpNorm_ofReal_norm_toLp_smul_top hρ x
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  refine ENNReal.rpow_left_injective hpr.ne' ?_
  simp only
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hp hm.aestronglyMeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ← lintegral_ofReal_norm_toLp_smul_rpow hρ]
  simp only [eNorm_eq_self]

end MeasureTheory.Measure
