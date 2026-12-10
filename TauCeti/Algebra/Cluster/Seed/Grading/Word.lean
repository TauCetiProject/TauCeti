/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.GVector
public import TauCeti.Algebra.Cluster.Seed.CommonLaurent
public import TauCeti.Algebra.Cluster.Seed.Grading.Basic
public import TauCeti.Algebra.Cluster.Seed.Principal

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
For seeds with principal extension, the degrees of the mutable coordinates are the `g`-vectors.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §§4–6.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §6, Proposition 6.6.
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
  | @cons a b v k w hab _ ih =>
    rw [ExchangeMatrix.degreeMutationWord_cons, ← hab.exchange_eq]
    exact ih (hg.mutation hab)

omit [DecidableEq K] in
private theorem coe_decompose_rangeGrading_congr [DecidableEq H]
    (s : Seed c row u B) {g₁ g₂ : (I →₀ ℤ) →ₗ[ℤ] H} (hg : g₁ = g₂)
    {x : B} (hx₁ hx₂ : x ∈ s.chart.eval.range) (d : H) :
    ((DirectSum.decompose (s.chart.eval.range.grading (s.chart.grade g₁.toAddMonoidHom))
        ⟨x, hx₁⟩ d : s.chart.eval.range) : B) =
      ((DirectSum.decompose (s.chart.eval.range.grading (s.chart.grade g₂.toAddMonoidHom))
          ⟨x, hx₂⟩ d : s.chart.eval.range) : B) := by
  subst hg
  -- The two range elements represent the same ambient element regardless of the witnesses.
  have hx : (⟨x, hx₁⟩ : s.chart.eval.range) = ⟨x, hx₂⟩ := Subtype.ext rfl
  rw [hx]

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
    exact coe_decompose_rangeGrading_congr a
      (ExchangeMatrix.degreeMutationWord_nil a.state.exchange g).symm _ _ d
  | @cons a b v k w hab _ ih =>
    have hx' : x ∈ b.upperClusterAlgebra Set.univ := by
      rwa [hab.step.reachable.upperClusterAlgebra_eq Set.univ]
    have hstep := hab.coe_decompose_eq g (hg.apply k)
      (s := a) (t := b)
      (a.chartAlgebra_univ_eq_range ▸ a.upperClusterAlgebra_le_chartAlgebra_self Set.univ hx)
      (b.chartAlgebra_univ_eq_range ▸ b.upperClusterAlgebra_le_chartAlgebra_self Set.univ hx') d
    have hrest := ih (hg.mutation hab) hx'
    have hdeg : b.state.exchange.degreeMutationWord (a.state.exchange.degreeMutation k g) w =
        a.state.exchange.degreeMutationWord g (k :: w) := by
      rw [ExchangeMatrix.degreeMutationWord_cons, ← hab.exchange_eq]
    exact (hstep.trans hrest).trans (coe_decompose_rangeGrading_congr v hdeg _ _ d)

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
  h.monomial_mem_grade_of_subset hg hU fun k ↦ by
    rw [Finsupp.single_apply]
    split <;> decide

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
    (a := Finsupp.single i 1) fun k ↦ by
      rw [Finsupp.single_apply]
      split <;> decide

end Word

section GradedAlgebras

variable {𝕂 R I K B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B] [AddCommGroup H]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

omit [DecidableEq K] in
/-- Every chart algebra is homogeneous inside the chart range for any exponent degree map. -/
theorem isHomogeneous_chartAlgebra [DecidableEq H] (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.SetLike.IsHomogeneous (s.chart.eval.range.grading (s.chart.grade g.toAddMonoidHom))
      ((s.chartAlgebra S).comap s.chart.eval.range.val) := by
  simpa only [s.chartAlgebra_eq_subalgebra S] using
    s.chart.isHomogeneous_subalgebra g.toAddMonoidHom (chartExponents row S)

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

/-- Whenever every cluster variable lies in the upper cluster algebra, the cluster algebra is
homogeneous inside the initial chart range for any cluster grading. -/
theorem isHomogeneous_clusterAlgebra_of_subset [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.SetLike.IsHomogeneous (s.chart.eval.range.grading (s.chart.grade g.toAddMonoidHom))
      ((s.clusterAlgebra S).comap s.chart.eval.range.val) := by
  rw [s.comap_clusterAlgebra_eq_adjoin S
    (clusterAlgebra_le_range_of_clusterVariables_subset_upperClusterAlgebra hU S)]
  refine Algebra.isHomogeneous_adjoin fun x hx ↦ ?_
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_range, Set.mem_image,
    mem_clusterVariables_iff] at hx
  rcases hx with (⟨t, ht, k, htx⟩ | ⟨j, hj⟩) | ⟨j, _, hj⟩
  · obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
    refine ⟨s.state.exchange.degreeMutationWord g w (Finsupp.single (row k) 1), ?_⟩
    rw [Subalgebra.mem_grading_iff, ← Subalgebra.val_apply, htx,
      hw.mem_grade_iff_of_mem_upperClusterAlgebra hg
        (hU (mutable_coordinate_mem_clusterVariables ht k))]
    exact t.chart.monomial_mem_grade _ _
  · refine ⟨g (Finsupp.single j.val 1), ?_⟩
    rw [Subalgebra.mem_grading_iff, ← Subalgebra.val_apply, ← hj]
    exact s.chart.monomial_mem_grade g.toAddMonoidHom _
  · refine ⟨g (-Finsupp.single j.val 1), ?_⟩
    rw [Subalgebra.mem_grading_iff, ← Subalgebra.val_apply, ← hj, s.chart.monomial_inv s.isAlt]
    exact s.chart.monomial_mem_grade g.toAddMonoidHom _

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
cluster grading. -/
@[instance_reducible]
noncomputable def clusterAlgebraGradedAlgebra [DecidableEq H] {s : Seed c row u D}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    GradedAlgebra ((s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom)) :=
  (isInternal_clusterAlgebraGrading hg S).gradedAlgebra

end DivisionRing

section Principal

variable {𝕂 R K B' D : Type*} [CommMonoidWithZero 𝕂] [Fintype K] [DecidableEq K]

/-- The initial principal degree map is a cluster grading for every seed whose extended
exchange matrix is `E.principalExtension`. -/
theorem isGrading_principalDegree [CommSemiring R] [Semiring B'] [Algebra R B']
    {c : CoefficientSystem 𝕂 R} {u : Rˣ} {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u B'}
    (hE : s.state.exchange = E.principalExtension) :
    s.IsGrading (E.principalDegree []) := by
  rw [s.isGrading_iff_of_isAddTorsionFree]
  intro k
  simpa only [hE, ExchangeMatrix.mutationWord_nil] using E.principalDegree_column_eq_zero [] k

/-- Over a division ring, every mutable coordinate reached from a seed with principal
extension `E.principalExtension` is homogeneous of degree equal to its `g`-vector. -/
theorem IsMutationWord.principal_coordinate_mem_grade [CommRing R] [DivisionRing D] [Algebra R D]
    {c : CoefficientSystem 𝕂 R} {u : Rˣ} {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s t : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u D}
    (hE : s.state.exchange = E.principalExtension)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single (Sum.inl j) 1) : D) ∈
      s.chart.grade (E.principalDegree []).toAddMonoidHom ((E.gMatrix w).col j) := by
  have hmem := h.coordinate_mem_grade (isGrading_principalDegree hE) (Sum.inl j)
  have hdeg : s.state.exchange.degreeMutationWord (E.principalDegree []) w =
      E.principalDegree w := by
    rw [hE, E.degreeMutationWord_principalDegree_nil]
  rwa [hdeg, ← E.gMatrix_col w j] at hmem

/-- Over a division ring, the finite Laurent expansion of a mutable coordinate reached from a
seed with principal extension is homogeneous of degree equal to its `g`-vector. -/
theorem IsMutationWord.principal_laurentExpansion_mem_grade [CommRing R] [DivisionRing D]
    [Algebra R D] {c : CoefficientSystem 𝕂 R} {u : Rˣ}
    {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s t : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u D}
    (hE : s.state.exchange = E.principalExtension)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    s.chart.laurentExpansion
        ⟨t.chart.monomial (Finsupp.single (Sum.inl j) 1),
          s.chartAlgebra_univ_eq_range ▸ h.reachable.coordinate_mem_chartAlgebra (Sum.inl j)⟩ ∈
      TwistedMonoidAlgebra.gradeByAddHom R (K ⊕ K →₀ ℤ) (QuantumTorus.factorSet u s.form)
        (E.principalDegree []).toAddMonoidHom ((E.gMatrix w).col j) := by
  rw [← s.chart.mem_grade_iff_eval_mem, s.chart.eval_laurentExpansion]
  exact h.principal_coordinate_mem_grade hE j

/-- The initial principal degree map is a cluster grading for `principalQuantum E`. -/
theorem isGrading_principalQuantum (E : ExchangeMatrix (Function.Embedding.refl K)) :
    (principalQuantum E).IsGrading (E.principalDegree []) :=
  isGrading_principalDegree (by simp)

/-- Every mutable coordinate reached from `principalQuantum E` is homogeneous in the initial
quantum chart of degree equal to its `g`-vector. -/
theorem IsMutationWord.principalQuantum_coordinate_mem_grade
    {E : ExchangeMatrix (Function.Embedding.refl K)}
    {t} {w : List K} (h : (principalQuantum E).IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single (Sum.inl j) 1)).val ∈
      (principalQuantum E).chart.grade (E.principalDegree []).toAddMonoidHom
        ((E.gMatrix w).col j) :=
  h.principal_coordinate_mem_grade (by simp) j

/-- Rank-one principal check: with initial degrees `deg(e₁) = 1` and `deg(e₂) = 0`, the mutated
mutable coordinate `X₁'` is homogeneous of degree `-1` in the initial quantum chart. -/
theorem principalQuantum_rankOne_coordinate_mem_grade
    (E : ExchangeMatrix (Function.Embedding.refl Unit)) {t}
    (h : (principalQuantum E).IsMutation () t) :
    (E.principalDegree [] (Finsupp.single (Sum.inl ()) 1) = fun _ ↦ 1) ∧
    (E.principalDegree [] (Finsupp.single (Sum.inr ()) 1) = 0) ∧
    (t.chart.monomial (Finsupp.single (Sum.inl ()) 1)).val ∈
      (principalQuantum E).chart.grade (E.principalDegree []).toAddMonoidHom (fun _ ↦ -1) := by
  have hm : E.principalDegree [] (Finsupp.single (Sum.inl ()) 1) = fun _ ↦ 1 := by
    rw [← E.gMatrix_col [] (), E.gMatrix_nil]
    ext i
    simp
  have hf : E.principalDegree [] (Finsupp.single (Sum.inr ()) 1) = 0 := by
    rw [E.principalDegree_single_inr]
    ext i
    rw [Subsingleton.elim i ()]
    simpa using E.matrix_row_self ()
  have hcol : (E.gMatrix [()]).col () = fun _ ↦ -1 := by
    have hrec := E.gMatrix_col_append_singleton_self [] ()
    rw [List.nil_append, E.gMatrix_nil] at hrec
    ext i
    rw [Subsingleton.elim i (), hrec]
    have hez : ∀ j : Unit, E.matrix j () = 0 := fun j ↦ by
      rw [Subsingleton.elim j ()]
      exact E.matrix_row_self ()
    simp [Matrix.mulVec, dotProduct, E.mutationWord_nil, hez]
  refine ⟨hm, hf, ?_⟩
  have hword : (principalQuantum E).IsMutationWord [()] t :=
    IsMutationWord.cons h (IsMutationWord.nil _)
  simpa only [hcol] using hword.principalQuantum_coordinate_mem_grade ()

end Principal

end TauCeti.Seed
