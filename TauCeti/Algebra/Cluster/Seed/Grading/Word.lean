/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.Cluster.Seed.CommonLaurent
public import TauCeti.Algebra.Cluster.Seed.Grading.Basic
public import TauCeti.Algebra.Cluster.Seed.Grading.ChartAlgebra

import Mathlib.Data.Finsupp.Order

/-!
# Cluster gradings along mutation words and graded algebras

A cluster grading `g` on a seed `s` transports along every finite admitted mutation word via
`ExchangeMatrix.degreeMutationWord`. Whenever an element belongs to all chart ranges along a word
(in particular, whenever it lies in the upper cluster algebra with all frozen coordinates inverted),
its homogeneous components coincide in all charts along the word.

Consequently, every chart algebra, upper cluster algebra, and (under the Laurent property, in
particular over any division ring) cluster algebra inherits an internal graded-algebra structure
from `g`. When the Laurent property holds, every reachable monomial with nonnegative mutable
exponents is homogeneous of its transported degree in the initial chart and quantum torus.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §§4–6.
* L. Bai, X. Chen, M. Ding and F. Xu, *Generalized quantum cluster algebras: the Laurent
  phenomenon and upper bounds*, §2, for polynomial gradings.
-/

public section

namespace TauCeti.Seed

section Word

variable {𝕂 R I K B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B] [AddCommGroup H]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Iterated seed mutation transports every cluster grading along `degreeMutationWord`. -/
theorem IsGrading.mutationWord {s t : Seed c row u B} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) :
    t.IsGrading (s.state.exchange.degreeMutationWord g w) := by
  induction h generalizing g with
  | nil => simpa only [ExchangeMatrix.degreeMutationWord_nil] using hg
  | cons hab _ ih =>
    rw [ExchangeMatrix.degreeMutationWord_cons, ← hab.exchange_eq]
    exact ih (hg.mutation hab)

/-- On the upper cluster algebra with all frozen coordinates inverted, the homogeneous components
of a cluster grading coincide along every admitted mutation word. -/
theorem IsMutationWord.coe_decompose_eq_of_mem_upperClusterAlgebra [DecidableEq H]
    {s t : Seed c row u B} {w : List K} (h : s.IsMutationWord w t)
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    {x : B} (hx : x ∈ s.upperClusterAlgebra Set.univ) (d : H) :
    ((DirectSum.decompose (s.chart.eval.range.grading (s.chart.grade g.toAddMonoidHom))
        ⟨x, (s.chartAlgebra_univ_eq_range ▸ s.upperClusterAlgebra_le_chartAlgebra_self Set.univ hx)⟩
        d : s.chart.eval.range) : B) =
      ((DirectSum.decompose
          (t.chart.eval.range.grading
            (t.chart.grade (s.state.exchange.degreeMutationWord g w).toAddMonoidHom))
          ⟨x, (t.chartAlgebra_univ_eq_range ▸
            s.upperClusterAlgebra_le_chartAlgebra h.reachable Set.univ hx)⟩
          d : t.chart.eval.range) : B) := by
  induction h generalizing g with
  | @nil a =>
    exact a.chart.coe_decompose_rangeGrading_congr
      (congrArg LinearMap.toAddMonoidHom
        (a.state.exchange.degreeMutationWord_nil g).symm) _ _ d
  | @cons a b v k w hab _ ih =>
    have hx' : x ∈ b.upperClusterAlgebra Set.univ := by
      rwa [hab.step.reachable.upperClusterAlgebra_eq Set.univ]
    have hstep := hab.coe_decompose_eq g ((a.isGrading_iff g).mp hg k)
      (s := a) (t := b)
      (a.chartAlgebra_univ_eq_range ▸ a.upperClusterAlgebra_le_chartAlgebra_self Set.univ hx)
      (b.chartAlgebra_univ_eq_range ▸ b.upperClusterAlgebra_le_chartAlgebra_self Set.univ hx') d
    have hrest := ih (hg.mutation hab) hx'
    have hdeg : b.state.exchange.degreeMutationWord (a.state.exchange.degreeMutation k g) w =
        a.state.exchange.degreeMutationWord g (k :: w) := by
      rw [ExchangeMatrix.degreeMutationWord_cons, ← hab.exchange_eq]
    exact (hstep.trans hrest).trans (v.chart.coe_decompose_rangeGrading_congr
      (congrArg LinearMap.toAddMonoidHom hdeg) _ _ d)

/-- An element of the upper cluster algebra with all frozen coordinates inverted is homogeneous
in `s` iff it is homogeneous of the transported degree in any seed reached by an admitted word. -/
theorem IsMutationWord.mem_grade_iff_of_mem_upperClusterAlgebra
    {s t : Seed c row u B} {w : List K} (h : s.IsMutationWord w t)
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    {x : B} (hx : x ∈ s.upperClusterAlgebra Set.univ) (d : H) :
    x ∈ s.chart.grade g.toAddMonoidHom d ↔
      x ∈ t.chart.grade (s.state.exchange.degreeMutationWord g w).toAddMonoidHom d := by
  classical
  have hsx : x ∈ s.chart.eval.range :=
    s.chartAlgebra_univ_eq_range ▸ s.upperClusterAlgebra_le_chartAlgebra_self Set.univ hx
  have htx : x ∈ t.chart.eval.range :=
    t.chartAlgebra_univ_eq_range ▸ s.upperClusterAlgebra_le_chartAlgebra h.reachable Set.univ hx
  rw [s.chart.mem_grade_iff_coe_decompose_eq _ ⟨x, hsx⟩ d,
    t.chart.mem_grade_iff_coe_decompose_eq _ ⟨x, htx⟩ d,
    h.coe_decompose_eq_of_mem_upperClusterAlgebra hg hx d]

/-- Under the Laurent property, a reachable monomial with nonnegative mutable exponents is
homogeneous in the initial chart, with degree given by `degreeMutationWord`. -/
theorem IsMutationWord.monomial_mem_grade_of_subset {s t : Seed c row u B} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    {a : I →₀ ℤ} (ha : ∀ k, 0 ≤ a (row k)) :
    (t.chart.monomial a : B) ∈
      s.chart.grade g.toAddMonoidHom (s.state.exchange.degreeMutationWord g w a) :=
  (h.mem_grade_iff_of_mem_upperClusterAlgebra hg
    (clusterAlgebra_le_upperClusterAlgebra_of_subset hU
      (h.reachable.monomial_mem_clusterAlgebra ha)) _).mpr (t.chart.monomial_mem_grade _ _)

/-- Under the Laurent property, every reachable coordinate is homogeneous in the initial chart,
with degree given by `degreeMutationWord`. -/
theorem IsMutationWord.coordinate_mem_grade_of_subset {s t : Seed c row u B} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈
      s.chart.grade g.toAddMonoidHom
        (s.state.exchange.degreeMutationWord g w (Finsupp.single i 1)) :=
  h.monomial_mem_grade_of_subset hg hU fun k ↦ (Finsupp.single_nonneg.mpr zero_le_one) (row k)

/-- Under the Laurent property, the Laurent expansion of a reachable monomial with nonnegative
mutable exponents is homogeneous of its transported degree in the initial quantum torus. -/
theorem IsMutationWord.laurentExpansion_monomial_mem_grade_of_subset
    {s t : Seed c row u B} {w : List K} (h : s.IsMutationWord w t)
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    {a : I →₀ ℤ} (ha : ∀ k, 0 ≤ a (row k)) :
    s.chart.laurentExpansion ⟨t.chart.monomial a,
        clusterAlgebra_le_range_of_clusterVariables_subset_upperClusterAlgebra hU Set.univ
          (h.reachable.monomial_mem_clusterAlgebra ha)⟩ ∈
      TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutationWord g w a) := by
  rw [← s.chart.mem_grade_iff_eval_mem, s.chart.eval_laurentExpansion]
  exact h.monomial_mem_grade_of_subset hg hU ha

/-- Under the Laurent property, the Laurent expansion of a reachable coordinate is homogeneous
of its transported degree in the initial quantum torus. -/
theorem IsMutationWord.laurentExpansion_coordinate_mem_grade_of_subset
    {s t : Seed c row u B} {w : List K} (h : s.IsMutationWord w t)
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ) (i : I) :
    s.chart.laurentExpansion ⟨t.chart.monomial (Finsupp.single i 1),
        clusterAlgebra_le_range_of_clusterVariables_subset_upperClusterAlgebra hU Set.univ
          (coordinate_mem_clusterAlgebra h.reachable Set.univ i)⟩ ∈
      TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutationWord g w (Finsupp.single i 1)) := by
  exact h.laurentExpansion_monomial_mem_grade_of_subset hg hU
    (a := Finsupp.single i 1) fun k ↦ (Finsupp.single_nonneg.mpr zero_le_one) (row k)

end Word

section GradedAlgebras

variable {𝕂 R I K B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B] [AddCommGroup H]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Every upper cluster algebra is homogeneous inside the initial chart range for any cluster
grading. -/
theorem isHomogeneous_upperClusterAlgebra [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.SetLike.IsHomogeneous (s.chart.eval.range.grading (s.chart.grade g.toAddMonoidHom))
      ((s.upperClusterAlgebra S).comap s.chart.eval.range.val) := by
  intro d x hx
  simp only [Subalgebra.mem_comap, Subalgebra.val_apply] at hx ⊢
  rw [mem_upperClusterAlgebra]
  intro t ht
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  have hxU : (x : B) ∈ s.upperClusterAlgebra Set.univ :=
    s.upperClusterAlgebra_mono (Set.subset_univ S) hx
  rw [hw.coe_decompose_eq_of_mem_upperClusterAlgebra hg hxU d]
  let xt : t.chart.eval.range :=
    ⟨(x : B), t.chartAlgebra_univ_eq_range ▸
      s.upperClusterAlgebra_le_chartAlgebra ht Set.univ hxU⟩
  have hxt : xt ∈ (t.chartAlgebra S).comap t.chart.eval.range.val := by
    simpa only [Subalgebra.mem_comap, Subalgebra.val_apply, xt] using
      s.upperClusterAlgebra_le_chartAlgebra ht S hx
  simpa only [Subalgebra.mem_comap, Subalgebra.val_apply] using
    isHomogeneous_chartAlgebra t (s.state.exchange.degreeMutationWord g w) S d hxt

/-- A cluster grading decomposes every upper cluster algebra of `s` as an internal direct sum. -/
theorem isInternal_upperClusterAlgebraGrading [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.IsInternal ((s.upperClusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom)) :=
  s.chart.isInternal_grading_of_isHomogeneous g.toAddMonoidHom
    ((s.upperClusterAlgebra_le_chartAlgebra_self S).trans (s.chartAlgebra_le_range S))
    (isHomogeneous_upperClusterAlgebra hg S)

/-- The `GradedAlgebra` structure on `s.upperClusterAlgebra S` induced by a cluster grading. -/
@[instance_reducible]
noncomputable def upperClusterAlgebraGradedAlgebra [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    GradedAlgebra ((s.upperClusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom)) :=
  (isInternal_upperClusterAlgebraGrading hg S).gradedAlgebra

/-- The degree of each generator, transported along its word for mutable coordinates
and computed in the initial chart for frozen coordinates and their inverses. -/
noncomputable def clusterGenDegree (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})
    (g : (I →₀ ℤ) →ₗ[ℤ] H) : s.ClusterGenIndex S → H :=
  Sum.elim
    (fun ⟨⟨⟨w, _⟩, _⟩, k⟩ ↦ s.state.exchange.degreeMutationWord g w (Finsupp.single (row k) 1))
    (Sum.elim (fun j ↦ g (Finsupp.single j.val 1)) (fun j ↦ g (-Finsupp.single j.val.val 1)))

/-- A mutable generator has the degree of its coordinate after transport along the word. -/
@[simp]
theorem clusterGenDegree_mutable {s t : Seed c row u B}
    (S : Set {i : I // i ∉ Set.range row}) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    {w : List K} (hw : s.IsMutationWord w t) (k : K) :
    s.clusterGenDegree S g (Sum.inl ⟨⟨⟨w, t⟩, hw⟩, k⟩) =
      s.state.exchange.degreeMutationWord g w (Finsupp.single (row k) 1) :=
  (rfl)

/-- A frozen generator has the degree of its coordinate in the initial chart. -/
@[simp]
theorem clusterGenDegree_frozen (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (j : {i : I // i ∉ Set.range row}) :
    s.clusterGenDegree S g (Sum.inr (Sum.inl j)) = g (Finsupp.single j.val 1) :=
  (rfl)

/-- A selected inverse generator has the degree of the negated frozen exponent. -/
@[simp]
theorem clusterGenDegree_frozen_inv (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (g : (I →₀ ℤ) →ₗ[ℤ] H) (j : S) :
    s.clusterGenDegree S g (Sum.inr (Sum.inr j)) = g (-Finsupp.single j.val.val 1) :=
  (rfl)

/-- Under the Laurent property, each generator is homogeneous of its transported degree. -/
theorem clusterGen_mem_grade {s : Seed c row u B} {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) (i : s.ClusterGenIndex S) :
    s.clusterGen S i ∈ (s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom)
      (s.clusterGenDegree S g i) := by
  rcases i with ⟨⟨⟨w, t⟩, hw⟩, k⟩ | j | j <;>
    simp only [Subalgebra.mem_grading_iff, coe_clusterGen_mutable, coe_clusterGen_frozen,
      coe_clusterGen_frozen_inv, clusterGenDegree_mutable, clusterGenDegree_frozen,
      clusterGenDegree_frozen_inv, s.chart.monomial_inv s.isAlt]
  · exact hw.coordinate_mem_grade_of_subset hg hU (row k)
  · exact s.chart.monomial_mem_grade g.toAddMonoidHom _
  · exact s.chart.monomial_mem_grade g.toAddMonoidHom _

/-- Whenever every cluster variable lies in the upper cluster algebra, the cluster algebra is
homogeneous inside the initial chart range for any cluster grading. -/
theorem isHomogeneous_clusterAlgebra_of_subset [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.SetLike.IsHomogeneous (s.chart.eval.range.grading (s.chart.grade g.toAddMonoidHom))
      ((s.clusterAlgebra S).comap s.chart.eval.range.val) := by
  have hT := clusterAlgebra_le_range_of_clusterVariables_subset_upperClusterAlgebra hU S
  rw [s.clusterAlgebra_def S] at hT ⊢
  rw [Algebra.comap_val_adjoin hT]
  refine Algebra.isHomogeneous_adjoin fun x hx ↦ ?_
  have hx' : (x : B) ∈ s.clusterAlgebra S := s.clusterAlgebra_def S ▸ Algebra.subset_adjoin hx
  have hgen : (⟨x, hx'⟩ : s.clusterAlgebra S) ∈ Set.range (s.clusterGen S) := by
    rw [s.range_clusterGen S]
    exact hx
  obtain ⟨i, hi⟩ := hgen
  have heq : (s.clusterGen S i : B) = (x : B) := congrArg Subtype.val hi
  refine ⟨s.clusterGenDegree S g i, ?_⟩
  rw [Subalgebra.mem_grading_iff, ← heq]
  exact (Subalgebra.mem_grading_iff _ _).mp (s.clusterGen_mem_grade hg hU S i)

/-- Whenever every cluster variable lies in the upper cluster algebra, a cluster grading
decomposes `s.clusterAlgebra S` as an internal direct sum. -/
theorem isInternal_clusterAlgebraGrading_of_subset [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.IsInternal ((s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom)) :=
  s.chart.isInternal_grading_of_isHomogeneous g.toAddMonoidHom
    (clusterAlgebra_le_range_of_clusterVariables_subset_upperClusterAlgebra hU S)
    (isHomogeneous_clusterAlgebra_of_subset hg hU S)

/-- The `GradedAlgebra` structure on `s.clusterAlgebra S` induced by a cluster grading when
the Laurent property holds. -/
@[instance_reducible]
noncomputable def clusterAlgebraGradedAlgebraOfSubset [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    GradedAlgebra ((s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom)) :=
  (isInternal_clusterAlgebraGrading_of_subset hg hU S).gradedAlgebra

end GradedAlgebras

section DivisionRing

variable {𝕂 R I K D H : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [DivisionRing D] [Algebra R D] [AddCommGroup H]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Over a division ring, every reachable monomial with nonnegative mutable exponents is
homogeneous in the initial chart, with degree given by `degreeMutationWord`. -/
theorem IsMutationWord.monomial_mem_grade {s t : Seed c row u D} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    {a : I →₀ ℤ} (ha : ∀ k, 0 ≤ a (row k)) :
    (t.chart.monomial a : D) ∈
      s.chart.grade g.toAddMonoidHom (s.state.exchange.degreeMutationWord g w a) := by
  exact h.monomial_mem_grade_of_subset hg s.clusterVariables_subset_upperClusterAlgebra_univ ha

/-- Over a division ring, every reachable coordinate is homogeneous in the initial chart, with
degree given by `degreeMutationWord`. -/
theorem IsMutationWord.coordinate_mem_grade {s t : Seed c row u D} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : D) ∈
      s.chart.grade g.toAddMonoidHom
        (s.state.exchange.degreeMutationWord g w (Finsupp.single i 1)) :=
  h.coordinate_mem_grade_of_subset hg s.clusterVariables_subset_upperClusterAlgebra_univ i

/-- Over a division ring, the unique finite Laurent representative of any reachable monomial with
nonnegative mutable exponents is homogeneous of its transported degree in the initial quantum
torus. -/
theorem IsMutationWord.laurentExpansion_monomial_mem_grade {s t : Seed c row u D} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    {a : I →₀ ℤ} (ha : ∀ k, 0 ≤ a (row k)) :
    s.chart.laurentExpansion
        ⟨t.chart.monomial a,
          s.chartAlgebra_univ_eq_range ▸ h.reachable.monomial_mem_chartAlgebra ha⟩ ∈
      TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutationWord g w a) := by
  exact h.laurentExpansion_monomial_mem_grade_of_subset hg
    s.clusterVariables_subset_upperClusterAlgebra_univ ha

/-- Over a division ring, the unique finite Laurent representative of any reachable coordinate is
homogeneous of its transported degree in the initial quantum torus. -/
theorem IsMutationWord.laurentExpansion_coordinate_mem_grade {s t : Seed c row u D} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (i : I) :
    s.chart.laurentExpansion
        ⟨t.chart.monomial (Finsupp.single i 1),
          s.chartAlgebra_univ_eq_range ▸ h.reachable.coordinate_mem_chartAlgebra i⟩ ∈
      TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutationWord g w (Finsupp.single i 1)) := by
  exact h.laurentExpansion_coordinate_mem_grade_of_subset hg
    s.clusterVariables_subset_upperClusterAlgebra_univ i

/-- Over a division ring, every cluster grading decomposes every cluster algebra of `s` as an
internal direct sum. -/
theorem isInternal_clusterAlgebraGrading [DecidableEq H] {s : Seed c row u D}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.IsInternal ((s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom)) :=
  isInternal_clusterAlgebraGrading_of_subset hg s.clusterVariables_subset_upperClusterAlgebra_univ S

/-- Over a division ring, the `GradedAlgebra` structure on `s.clusterAlgebra S` induced by a
cluster grading. This is the general structure specialized to the Laurent property of the seed. -/
@[expose, instance_reducible]
noncomputable def clusterAlgebraGradedAlgebra [DecidableEq H] {s : Seed c row u D}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    GradedAlgebra ((s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom)) :=
  clusterAlgebraGradedAlgebraOfSubset hg s.clusterVariables_subset_upperClusterAlgebra_univ S

end DivisionRing

end TauCeti.Seed
