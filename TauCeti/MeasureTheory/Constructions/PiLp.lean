/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Measures on `L^p` products

Over a one-element index type `ι`, reading off the unique coordinate and including it back with
`PiLp.single` are inverse to each other. So every measure on `PiLp p (fun _ : ι => X)` is the
image of its law on the unique coordinate under `PiLp.single p default`. This reduces a
one-dimensional identification of a law on `PiLp p (fun _ : ι => X)` (e.g. `EuclideanSpace ℝ ι`)
to its coordinate marginal. Over any finite index type, including a law on one coordinate changes
neither the norm nor the moments.

On a finite product of finite-dimensional real Hausdorff topological vector spaces, the points `x`
with a prescribed coordinate `x j = a` in a nontrivial factor form a translate of a proper
subspace, the kernel of the `j`-th projection, hence a null set for every additive Haar measure,
for every exponent `p`.

## Main results

* `PiLp.map_single_map_eval`: over a one-element index type, a measure is the image of its
  coordinate law under `PiLp.single p default`.
* `PiLp.memLp_id_map_single_iff`: a law on one factor and its image under `PiLp.single p i` have
  the same finite moments.
* `PiLp.addHaar_setOf_apply_eq_eq_zero`: a coordinate hyperplane `{x | x j = a}` in a nontrivial
  factor is null for every additive Haar measure.
* `PiLp.measurePreserving_apply_map_toLp_pi`: the `i`-th coordinate pushes a product of
  probability measures, transported to `PiLp p β`, to its `i`-th factor.
* `PiLp.measurePreserving_apply_restrict_map_toLp_pi`: on a box whose sides in the other factors
  have measure `1`, such as a unit cube, the `i`-th coordinate pushes the product measure to the
  `i`-th factor measure on the `i`-th side.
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

/-- The image of a measure on the `i`-th factor under the inclusion `PiLp.single p i` has a finite
`q`-th moment exactly when the measure does, because the inclusion preserves the norm. -/
theorem memLp_id_map_single_iff [Fact (1 ≤ p)] [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, BorelSpace (β i)]
    [∀ i, SecondCountableTopology (β i)] {q : ℝ≥0∞} (i : ι) {μ : Measure (β i)} :
    MemLp id q (μ.map (single p i)) ↔ MemLp id q μ := by
  have hm : Measurable (single p i : β i → PiLp p β) := measurable_single i
  rw [memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable, Function.id_comp]
  exact memLp_congr_norm hm.aestronglyMeasurable aestronglyMeasurable_id
    (.of_forall fun x ↦ by simp)

/-- The `i`-th coordinate of a finite `L^p` product pushes the image under `WithLp.toLp p` of a
product of probability measures forward to the `i`-th factor measure. -/
theorem measurePreserving_apply_map_toLp_pi [Fintype ι] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun x : PiLp p β ↦ x i) ((Measure.pi μ).map (WithLp.toLp p)) (μ i) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_map (by fun_prop) (WithLp.measurable_toLp p _)]
  exact (measurePreserving_eval μ i).map_eq

/-- Let `{x | ∀ j, x j ∈ t j}` be a box in a finite `L^p` product whose sides `t j`, `j ≠ i`, have
measure `1`. The `i`-th coordinate pushes the product measure on this box forward to the `i`-th
factor measure on `t i`. For Lebesgue measure this applies to cubes of side `1`. The sides need not
be measurable. -/
theorem measurePreserving_apply_restrict_map_toLp_pi [Fintype ι] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (β i)) [∀ i, SigmaFinite (μ i)] {t : ∀ i, Set (β i)} {i : ι}
    (ht : ∀ j ≠ i, μ j (t j) = 1) :
    MeasurePreserving (fun x : PiLp p β ↦ x i)
      (((Measure.pi μ).map (WithLp.toLp p)).restrict {x | ∀ j, x j ∈ t j})
      ((μ i).restrict (t i)) := by
  classical
  refine ⟨by fun_prop, ?_⟩
  have hbox : WithLp.toLp p ⁻¹' {x : PiLp p β | ∀ j, x j ∈ t j} = Set.univ.pi t := by
    ext x
    simp
  rw [← MeasurableEquiv.coe_toLp, (MeasurableEquiv.toLp p _).restrict_map,
    MeasurableEquiv.coe_toLp, hbox, Measure.restrict_pi_pi,
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp p _)]
  refine (Measure.pi_map_eval _ i).trans ?_
  rw [Finset.prod_eq_one fun j hj ↦ by simpa using ht j (Finset.ne_of_mem_erase hj), one_smul]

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
