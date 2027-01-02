/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.NonemptyCompacts
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# The Boolean model: hitting numbers and volume fraction

An enumerated germ-grain process consists of a count `κ : Ω → ℕ∞`, germs `X ω n` and grains
`G ω n`, of which those with `n < κ ω` are present. Its germ-grain measure is the counting
measure `∑_{n < κ} δ_{(X n, G n)}`, and its union set is `⋃_{n < κ} (X n + G n)` when the grains
are nonempty compact sets. The process is a *Boolean model* in `ℝ^d` with intensity `γ` and grain
law `Q` when the germ-grain measure is a Poisson random measure with intensity `γ λ_d ⊗ Q` and
the grains have finite mean parallel volumes, `∫⁻ λ_d(K + C) dQ < ∞` for every compact `C`. The
nonempty compact sets carry the Borel σ-algebra of the Hausdorff metric,
`TauCeti.compactsMeasurableSpace`.

## Main definitions

* `TauCeti.germGrainMeasure κ X G ω`: the germ-grain measure, for germs and marks in arbitrary
  measurable spaces.
* `TauCeti.booleanSet κ X G ω`: the union set, and `TauCeti.booleanClosed κ X G ω`: its closure
  as a closed set.
* `TauCeti.IsBooleanModel P κ X G γ Q`: the Boolean model.

## Main results

* `TauCeti.germGrainMeasure_apply`: the germ-grain measure of a measurable set is the number of
  present indices whose germ-grain pair lies in the set; `germGrainMeasure_apply_lt_top_iff` and
  `germGrainMeasure_apply_eq_zero_iff` are its two consequences used here.
* `TauCeti.isClosed_booleanSet_of_finite_hits_closedBall`: if every closed ball about the origin
  is hit by finitely many of the translated grains, the union set is closed.
* `MeasureTheory.Measure.prod_smul_setOf_vadd_inter_nonempty` computes the intensity of
  germ-grain pairs whose translated grain hits a closed set `C` as `γ ∫⁻ λ_d(K - C) dQ`.
* `TauCeti.IsBooleanModel.ae_forall_grain`: a property of almost every grain for the grain law
  almost surely holds for every present grain.
* `TauCeti.IsBooleanModel.integrable_volume_real_add`,
  `TauCeti.IsBooleanModel.toReal_lintegral_volume_add`: the parallel volume `λ_d(K + C)` of the
  grain by a compact set `C` is integrable, and its lower integral, read as a real number, is its
  Bochner integral.
* `TauCeti.IsBooleanModel.hasLaw_hitCount`: the number of translated grains hitting a compact set
  `C` is Poisson with the finite mean `γ ∫⁻ λ_d(K - C) dQ`.
* `TauCeti.IsBooleanModel.ae_isClosed_booleanSet`: the union set is almost surely closed.
* `TauCeti.IsBooleanModel.measureReal_setOf_disjoint`: the closed union set misses a compact set
  `C` with probability `exp (-γ ∫⁻ λ_d(K - C) dQ)`.
* `TauCeti.IsBooleanModel.volumeFraction`: every point lies in the closed union set with
  probability `1 - exp (-γ ∫⁻ λ_d(K) dQ)`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7, Cambridge
  University Press, 2018: Definition 17.1, p. 179, Theorem 17.3 and (17.6), p. 180, (17.8),
  p. 181, and Exercise 17.1, p. 185.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008: (9.3)–(9.4),
  p. 379, and Theorem 9.1.1, p. 380.

The hitting number and the volume fraction are adapted from B. Braams, `lean-MSSS`,
`MSSS/StochasticGeometry/RandomClosedSets.lean` (<https://github.com/bjbraams/lean-MSSS>), where
the grains are closed sets with the Fell σ-algebra and the germs and grains are given by their
joint law.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Metric TauCeti.Probability
open scoped ENNReal NNReal Topology Pointwise

attribute [local instance] TauCeti.compactsMeasurableSpace

namespace TauCeti

section GermGrain

variable {Ω E M : Type*}

section Measure

variable [MeasurableSpace E] [MeasurableSpace M] {κ : Ω → ℕ∞} {X : Ω → ℕ → E} {G : Ω → ℕ → M}
  {ω : Ω} {A : Set (E × M)}

/-- The germ-grain measure `∑_{n < κ} δ_{(X n, G n)}` of an enumerated germ-grain process with
count `κ`, germs `X` and grains (or marks) `G`. -/
noncomputable def germGrainMeasure (κ : Ω → ℕ∞) (X : Ω → ℕ → E) (G : Ω → ℕ → M) (ω : Ω) :
    Measure (E × M) :=
  Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n, G ω n) else 0

/-- The germ-grain measure is the sum over `n` of the Dirac measure at `(X n, G n)` when
`n < κ`, and of zero otherwise. -/
theorem germGrainMeasure_def (κ : Ω → ℕ∞) (X : Ω → ℕ → E) (G : Ω → ℕ → M) (ω : Ω) :
    germGrainMeasure κ X G ω =
      Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n, G ω n) else 0 :=
  (rfl)

/-- The germ-grain measure is a random measure when the count, the germs and the grains are
measurable. -/
@[fun_prop]
theorem measurable_germGrainMeasure [MeasurableSpace Ω]
    (hκ : Measurable κ) (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n) : Measurable (germGrainMeasure κ X G) := by
  exact MeasureTheory.measurable_sum_ite_dirac (X := fun ω n ↦ (X ω n, G ω n)) hκ
    fun n ↦ (hX n).prodMk (hG n)

/-- The germ-grain measure of a measurable set `A` is the number of indices `n < κ` whose
germ-grain pair `(X n, G n)` lies in `A`. -/
theorem germGrainMeasure_apply (κ : Ω → ℕ∞) (X : Ω → ℕ → E) (G : Ω → ℕ → M) (ω : Ω)
    (hA : MeasurableSet A) :
    germGrainMeasure κ X G ω A = {n : ℕ | (n : ℕ∞) < κ ω ∧ (X ω n, G ω n) ∈ A}.encard := by
  rw [germGrainMeasure_def, Measure.sum_apply _ hA, ← ENNReal.tsum_set_one,
    tsum_subtype _ fun _ ↦ (1 : ℝ≥0∞)]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : (n : ℕ∞) < κ ω <;> by_cases hm : (X ω n, G ω n) ∈ A <;>
    simp [hn, hm, Measure.dirac_apply' _ hA]

/-- The germ-grain measure of a measurable set `A` is finite exactly when finitely many indices
`n < κ` have their germ-grain pair in `A`. -/
theorem germGrainMeasure_apply_lt_top_iff (hA : MeasurableSet A) :
    germGrainMeasure κ X G ω A < ∞ ↔ {n : ℕ | (n : ℕ∞) < κ ω ∧ (X ω n, G ω n) ∈ A}.Finite := by
  rw [germGrainMeasure_apply κ X G ω hA, ← Set.encard_lt_top_iff, ENat.toENNReal_lt_top]

/-- The germ-grain measure of a measurable set `A` vanishes exactly when no index `n < κ` has
its germ-grain pair in `A`. -/
theorem germGrainMeasure_apply_eq_zero_iff (hA : MeasurableSet A) :
    germGrainMeasure κ X G ω A = 0 ↔ ∀ n : ℕ, (n : ℕ∞) < κ ω → (X ω n, G ω n) ∉ A := by
  rw [germGrainMeasure_apply κ X G ω hA, ENat.toENNReal_eq_zero, Set.encard_eq_zero,
    Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun n ↦ not_and

end Measure

section UnionSet

variable [TopologicalSpace E] [Add E] {κ : Ω → ℕ∞} {X : Ω → ℕ → E}
  {G : Ω → ℕ → NonemptyCompacts E} {ω : Ω}

/-- The union set `⋃_{n < κ} (X n + G n)` of an enumerated germ-grain process with nonempty
compact grains. -/
def booleanSet (κ : Ω → ℕ∞) (X : Ω → ℕ → E) (G : Ω → ℕ → NonemptyCompacts E) (ω : Ω) : Set E :=
  ⋃ n : ℕ, ⋃ (_ : (n : ℕ∞) < κ ω), X ω n +ᵥ (G ω n : Set E)

/-- The union set is the union of the translated grains `X n + G n` over `n < κ`. -/
theorem booleanSet_def (κ : Ω → ℕ∞) (X : Ω → ℕ → E) (G : Ω → ℕ → NonemptyCompacts E) (ω : Ω) :
    booleanSet κ X G ω = ⋃ n : ℕ, ⋃ (_ : (n : ℕ∞) < κ ω), X ω n +ᵥ (G ω n : Set E) :=
  (rfl)

/-- A point lies in the union set exactly when it lies in a translated grain `X n + G n` with
`n < κ`. -/
@[simp]
theorem mem_booleanSet_iff {x : E} :
    x ∈ booleanSet κ X G ω ↔ ∃ n : ℕ, (n : ℕ∞) < κ ω ∧ x ∈ X ω n +ᵥ (G ω n : Set E) := by
  simp only [booleanSet_def, mem_iUnion, exists_prop]

/-- The closure of the union set of an enumerated germ-grain process, as a closed set. -/
def booleanClosed (κ : Ω → ℕ∞) (X : Ω → ℕ → E) (G : Ω → ℕ → NonemptyCompacts E) (ω : Ω) :
    Closeds E :=
  Closeds.closure (booleanSet κ X G ω)

/-- The closed union set is the closure of the union set, as a closed set. -/
theorem booleanClosed_def (κ : Ω → ℕ∞) (X : Ω → ℕ → E) (G : Ω → ℕ → NonemptyCompacts E)
    (ω : Ω) : booleanClosed κ X G ω = Closeds.closure (booleanSet κ X G ω) :=
  (rfl)

/-- The carrier of the closed union set is the closure of the union set. -/
@[simp]
theorem coe_booleanClosed (κ : Ω → ℕ∞) (X : Ω → ℕ → E) (G : Ω → ℕ → NonemptyCompacts E)
    (ω : Ω) : (booleanClosed κ X G ω : Set E) = closure (booleanSet κ X G ω) := by
  rw [booleanClosed_def, Closeds.coe_closure]

/-- A point lies in the closed union set exactly when that set does not miss `{x}`. -/
theorem setOf_mem_booleanClosed_eq_compl (κ : Ω → ℕ∞) (X : Ω → ℕ → E)
    (G : Ω → ℕ → NonemptyCompacts E) (x : E) :
    {ω | x ∈ (booleanClosed κ X G ω : Set E)} =
      {ω | Disjoint (booleanClosed κ X G ω : Set E) {x}}ᶜ := by
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, Set.disjoint_singleton_right, not_not]

end UnionSet

/-- In a normed group, if every closed ball about the origin is hit by only finitely many of the
translated grains `X n + G n`, `n < κ`, then their union is closed: the family is locally
finite. -/
theorem isClosed_booleanSet_of_finite_hits_closedBall [NormedAddGroup E] {κ : Ω → ℕ∞}
    {X : Ω → ℕ → E} {G : Ω → ℕ → NonemptyCompacts E} {ω : Ω}
    (h : ∀ m : ℕ, {n : ℕ | (n : ℕ∞) < κ ω ∧
      ((X ω n +ᵥ (G ω n : Set E)) ∩ closedBall 0 m).Nonempty}.Finite) :
    IsClosed (booleanSet κ X G ω) := by
  rw [booleanSet_def]
  refine LocallyFinite.isClosed_iUnion (fun y ↦ ?_) fun n ↦ isClosed_iUnion_of_finite fun _ ↦
    ((G ω n).isCompact.vadd (X ω n)).isClosed
  obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
  refine ⟨closedBall 0 m, closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hm),
    (h m).subset fun n hn ↦ ?_⟩
  obtain ⟨z, hz, hzm⟩ := hn
  obtain ⟨hnκ, hz⟩ := mem_iUnion.1 hz
  exact ⟨hnκ, z, hz, hzm⟩

end GermGrain

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A **Boolean model** in `ℝ^d` with intensity `γ` and grain law `Q`: the germ-grain measure of
the enumerated germ-grain process `(κ, X, G)` is a Poisson random measure with intensity
`γ λ_d ⊗ Q`, and the grains have finite mean parallel volumes. -/
structure IsBooleanModel (P : Measure Ω) [IsProbabilityMeasure P] (κ : Ω → ℕ∞)
    (X : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))) : Prop where
  /-- The intensity is positive. -/
  intensity_pos : 0 < γ
  /-- The grain law is a probability measure. -/
  isProbabilityMeasure_grain : IsProbabilityMeasure Q
  /-- The count is measurable. -/
  measurable_count : Measurable κ
  /-- The germs are measurable. -/
  measurable_germ : ∀ n, Measurable fun ω ↦ X ω n
  /-- The grains are measurable, for the Borel σ-algebra of the Hausdorff metric. -/
  measurable_grain : ∀ n, Measurable fun ω ↦ G ω n
  /-- The germ-grain measure is a Poisson random measure with intensity `γ λ_d ⊗ Q`. -/
  poisson : IsPoissonRandomMeasure P (germGrainMeasure κ X G)
    ((ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod Q)
  /-- The mean parallel volume `∫⁻ λ_d(K + C) dQ` is finite for every compact set `C`. -/
  meanVolume_lt_top : ∀ C : Set (EuclideanSpace ℝ (Fin d)), IsCompact C →
    ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q < ∞

variable {P : Measure Ω} [IsProbabilityMeasure P] {κ : Ω → ℕ∞}
  {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}

namespace IsBooleanModel

/-- A property which holds for almost every grain under the grain law of a Boolean model almost
surely holds for every present grain. -/
theorem ae_forall_grain (h : IsBooleanModel P κ X G γ Q)
    {p : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → Prop} (hp : ∀ᵐ K ∂Q, p K) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, (n : ℕ∞) < κ ω → p (G ω n) := by
  have := h.isProbabilityMeasure_grain
  obtain ⟨B, hpB, hB, hQB⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  filter_upwards [h.poisson.ae_eq_zero (A := univ ×ˢ B) (by rw [Measure.prod_prod, hQB, mul_zero])]
    with ω hω n hn
  by_contra hpn
  exact (germGrainMeasure_apply_eq_zero_iff (MeasurableSet.univ.prod hB)).1 hω n hn
    ⟨mem_univ _, hpB hpn⟩

/-- For a Boolean model and a compact set `C`, the mean `γ ∫⁻ λ_d(K - C) dQ` is finite. -/
theorem ofReal_mul_lintegral_volume_sub_lt_top (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    ENNReal.ofReal γ * ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) - C) ∂Q < ∞ := by
  simp_rw [sub_eq_add_neg]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.meanVolume_lt_top _ hC.neg)

/-- For a Boolean model and a compact set `C`, the parallel volume `λ_d(K + C)` of the grain is
integrable. -/
theorem integrable_volume_real_add (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    Integrable (fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
      volume.real ((K : Set (EuclideanSpace ℝ (Fin d))) + C)) Q := by
  simp_rw [measureReal_def]
  exact integrable_toReal_of_lintegral_ne_top
    (volume.measurable_measure_coe_add (measurableSet_setOf_vadd_inter_nonempty
      hC.isClosed.neg)).aemeasurable (h.meanVolume_lt_top C hC).ne

/-- For a Boolean model and a compact set `C`, the mean parallel volume `∫⁻ λ_d(K + C) dQ`, read
as a real number, is the Bochner integral of the real parallel volume. -/
theorem toReal_lintegral_volume_add (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    (∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q).toReal =
      ∫ K, volume.real ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q := by
  have hm := volume.measurable_measure_coe_add (E := EuclideanSpace ℝ (Fin d))
    (measurableSet_setOf_vadd_inter_nonempty hC.isClosed.neg)
  simp_rw [measureReal_def]
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm (h.meanVolume_lt_top C hC).ne)).symm

/-- For a Boolean model, the intensity of the germ-grain pairs whose translated grain
hits a compact set is finite. -/
theorem prod_setOf_vadd_inter_nonempty_lt_top (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    (ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod Q
      {p | ((p.1 +ᵥ (p.2 : Set (EuclideanSpace ℝ (Fin d)))) ∩ C).Nonempty} < ∞ := by
  have := h.isProbabilityMeasure_grain
  rw [Measure.prod_smul_setOf_vadd_inter_nonempty _ _ _
    (measurableSet_setOf_vadd_inter_nonempty hC.isClosed)]
  exact h.ofReal_mul_lintegral_volume_sub_lt_top hC

/-- **Hitting numbers of a Boolean model.** The number of translated grains `X n + G n`, `n < κ`,
that hit a compact set `C` is Poisson with the finite mean `γ ∫⁻ λ_d(K - C) dQ`. -/
theorem hasLaw_hitCount (h : IsBooleanModel P κ X G γ Q) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) :
    ENNReal.ofReal γ * ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) - C) ∂Q < ∞ ∧
      HasLaw (fun ω ↦ germGrainMeasure κ X G ω
          {p | ((p.1 +ᵥ (p.2 : Set (EuclideanSpace ℝ (Fin d)))) ∩ C).Nonempty})
        ((poissonMeasure (ENNReal.ofReal γ *
            ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) - C) ∂Q).toNNReal).map
          (Nat.cast : ℕ → ℝ≥0∞)) P := by
  have := h.isProbabilityMeasure_grain
  refine ⟨h.ofReal_mul_lintegral_volume_sub_lt_top hC, ?_⟩
  rw [← Measure.prod_smul_setOf_vadd_inter_nonempty volume _ Q
    (measurableSet_setOf_vadd_inter_nonempty hC.isClosed)]
  exact h.poisson.hasLaw (measurableSet_setOf_vadd_inter_nonempty hC.isClosed)
    (h.prod_setOf_vadd_inter_nonempty_lt_top hC)

/-- The union set of a Boolean model is almost surely closed: almost surely every closed ball
about the origin is hit by finitely many translated grains. -/
theorem ae_isClosed_booleanSet (h : IsBooleanModel P κ X G γ Q) :
    ∀ᵐ ω ∂P, IsClosed (booleanSet κ X G ω) := by
  have hmeas (m : ℕ) : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × NonemptyCompacts (EuclideanSpace ℝ (Fin d)) |
        ((p.1 +ᵥ (p.2 : Set (EuclideanSpace ℝ (Fin d)))) ∩ closedBall 0 m).Nonempty} :=
    TauCeti.measurableSet_setOf_vadd_inter_nonempty isClosed_closedBall
  have hfin (m : ℕ) : ∀ᵐ ω ∂P, germGrainMeasure κ X G ω
      {p | ((p.1 +ᵥ (p.2 : Set (EuclideanSpace ℝ (Fin d)))) ∩ closedBall 0 m).Nonempty} < ∞ := by
    exact h.poisson.ae_lt_top (hmeas m)
      (h.prod_setOf_vadd_inter_nonempty_lt_top (isCompact_closedBall _ _))
  filter_upwards [ae_all_iff.2 hfin] with ω hω
  exact isClosed_booleanSet_of_finite_hits_closedBall fun m ↦
    (germGrainMeasure_apply_lt_top_iff (hmeas m)).1 (hω m)

/-- The carrier of the closed union set of a Boolean model almost surely equals its raw
union set. -/
theorem ae_coe_booleanClosed_eq_booleanSet (h : IsBooleanModel P κ X G γ Q) :
    ∀ᵐ ω ∂P, (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) =
      booleanSet κ X G ω := by
  filter_upwards [h.ae_isClosed_booleanSet] with ω hω
  rw [coe_booleanClosed, hω.closure_eq]

/-- For a Boolean model and a closed set `C`, the closed union set misses `C` almost surely
exactly when no translated grain hits `C`. -/
theorem setOf_disjoint_ae_eq (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsClosed C) :
    {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) C} =ᵐ[P]
      {ω | germGrainMeasure κ X G ω
        {p | ((p.1 +ᵥ (p.2 : Set (EuclideanSpace ℝ (Fin d)))) ∩ C).Nonempty} = 0} := by
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [h.ae_coe_booleanClosed_eq_booleanSet] with ω hω
  rw [hω,
    germGrainMeasure_apply_eq_zero_iff (measurableSet_setOf_vadd_inter_nonempty hC),
    booleanSet_def]
  simp only [Set.disjoint_iUnion_left, mem_ofPred_eq, Set.not_nonempty_iff_eq_empty,
    ← disjoint_iff_inter_eq_empty]

/-- For a Boolean model and a closed set `C`, the event that the closed union set misses `C`
is null measurable. -/
theorem nullMeasurableSet_setOf_disjoint (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsClosed C) :
    NullMeasurableSet
      {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) C} P :=
  (measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_setOf_vadd_inter_nonempty
    hC)).comp h.poisson.measurable) measurable_const).nullMeasurableSet.congr
    (h.setOf_disjoint_ae_eq hC).symm

/-- For a Boolean model, the event that a point lies in the closed union set is null
measurable. -/
theorem nullMeasurableSet_setOf_mem (h : IsBooleanModel P κ X G γ Q)
    (x : EuclideanSpace ℝ (Fin d)) :
    NullMeasurableSet {ω | x ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))} P := by
  rw [setOf_mem_booleanClosed_eq_compl]
  exact (h.nullMeasurableSet_setOf_disjoint isClosed_singleton).compl

/-- **Miss probabilities of a Boolean model.** The closed union set misses a compact set `C`
with probability `exp (-γ ∫⁻ λ_d(K - C) dQ)`. -/
theorem measureReal_setOf_disjoint (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    P.real {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) C} =
      Real.exp (-(γ * (∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) - C) ∂Q).toReal)) := by
  have := h.isProbabilityMeasure_grain
  have hmeas := measurableSet_setOf_vadd_inter_nonempty
    (M := EuclideanSpace ℝ (Fin d)) (α := EuclideanSpace ℝ (Fin d)) hC.isClosed
  rw [measureReal_congr (h.setOf_disjoint_ae_eq hC.isClosed),
    h.poisson.measureReal_apply_eq_zero_eq_exp hmeas
      (h.prod_setOf_vadd_inter_nonempty_lt_top hC).ne,
    Measure.prod_smul_setOf_vadd_inter_nonempty volume _ Q hmeas, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h.intensity_pos.le]

/-- **Volume fraction of a Boolean model.** Every point `x` lies in the closed union set with
probability `1 - exp (-γ ∫⁻ λ_d(K) dQ)`. -/
theorem volumeFraction (h : IsBooleanModel P κ X G γ Q) (x : EuclideanSpace ℝ (Fin d)) :
    (P {ω | x ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}).toReal =
      1 - Real.exp (-(γ * (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal)) := by
  have hvol (K : NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :
      volume ((K : Set (EuclideanSpace ℝ (Fin d))) - {x}) =
        volume (K : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Set.sub_singleton, Set.image_sub_right, measure_preimage_add_right]
  rw [setOf_mem_booleanClosed_eq_compl, ← measureReal_def,
    probReal_compl_eq_one_sub₀ (h.nullMeasurableSet_setOf_disjoint isClosed_singleton),
    h.measureReal_setOf_disjoint isCompact_singleton]
  simp_rw [hvol]

end IsBooleanModel

end Model

end TauCeti
