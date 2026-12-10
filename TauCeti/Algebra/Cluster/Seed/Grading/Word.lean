/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.GVector
public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra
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
from `g`. Over a division ring, every reachable monomial with nonnegative mutable exponents is
homogeneous of its transported degree in the initial chart and quantum torus, specializing to
principal `g`-vector homogeneity for principal binary seeds.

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
    have h_ex : b.state.exchange = a.state.exchange.mutation k := by
      rw [hab.state_eq, ExchangeData.mutation_exchange]
    rw [ExchangeMatrix.degreeMutationWord_cons, ← h_ex]
    exact ih (hg.mutation hab)

omit [DecidableEq K] in
private theorem coe_decompose_rangeGrading_congr [DecidableEq H]
    (s : Seed c row u B) {g₁ g₂ : (I →₀ ℤ) →ₗ[ℤ] H} (hg : g₁ = g₂)
    {x : B} (hx₁ hx₂ : x ∈ s.chart.eval.range) (d : H) :
    ((DirectSum.decompose (s.chart.rangeGrading g₁.toAddMonoidHom) ⟨x, hx₁⟩ d :
        s.chart.eval.range) : B) =
      ((DirectSum.decompose (s.chart.rangeGrading g₂.toAddMonoidHom) ⟨x, hx₂⟩ d :
        s.chart.eval.range) : B) := by
  subst hg
  rfl

/-- On the upper cluster algebra with all frozen coordinates inverted, the homogeneous components
of a cluster grading coincide along every admitted mutation word. -/
theorem IsMutationWord.coe_decompose_eq_of_mem_upperClusterAlgebra [DecidableEq H]
    {s t : Seed c row u B} {w : List K} (h : s.IsMutationWord w t)
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    {x : B} (hx : x ∈ s.upperClusterAlgebra Set.univ) (d : H) :
    ((DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom)
        ⟨x, (s.chartAlgebra_univ_eq_range ▸ s.upperClusterAlgebra_le_chartAlgebra_self Set.univ hx)⟩
        d : s.chart.eval.range) : B) =
      ((DirectSum.decompose
          (t.chart.rangeGrading (s.state.exchange.degreeMutationWord g w).toAddMonoidHom)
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
    have h_ex : b.state.exchange = a.state.exchange.mutation k := by
      rw [hab.state_eq, ExchangeData.mutation_exchange]
    have hdeg : b.state.exchange.degreeMutationWord (a.state.exchange.degreeMutation k g) w =
        a.state.exchange.degreeMutationWord g (k :: w) := by
      rw [ExchangeMatrix.degreeMutationWord_cons, ← h_ex]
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
  constructor
  · intro hxg
    have hdec : ((DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom)
        ⟨x, hsx⟩ d : s.chart.eval.range) : B) = x := by
      rw [DirectSum.decompose_of_mem_same (s.chart.rangeGrading g.toAddMonoidHom)
        ((s.chart.mem_rangeGrading_iff g.toAddMonoidHom).mpr hxg)]
    rw [← hdec, h.coe_decompose_eq_of_mem_upperClusterAlgebra hg hx d]
    exact (t.chart.mem_rangeGrading_iff _).mp
      (DirectSum.decompose (t.chart.rangeGrading _) ⟨x, htx⟩ d).property
  · intro hxg
    have hdec : ((DirectSum.decompose
        (t.chart.rangeGrading (s.state.exchange.degreeMutationWord g w).toAddMonoidHom)
        ⟨x, htx⟩ d : t.chart.eval.range) : B) = x := by
      rw [DirectSum.decompose_of_mem_same (t.chart.rangeGrading _)
        ((t.chart.mem_rangeGrading_iff _).mpr hxg)]
    rw [← hdec, ← h.coe_decompose_eq_of_mem_upperClusterAlgebra hg hx d]
    exact (s.chart.mem_rangeGrading_iff _).mp
      (DirectSum.decompose (s.chart.rangeGrading _) ⟨x, hsx⟩ d).property

end Word

section GradedAlgebras

variable {𝕂 R I K B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B] [AddCommGroup H]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

omit [DecidableEq K] in
/-- Every chart algebra is homogeneous inside the chart range for any exponent degree map. -/
theorem isHomogeneous_chartAlgebra [DecidableEq H] (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.SetLike.IsHomogeneous (s.chart.rangeGrading g.toAddMonoidHom)
      ((s.chartAlgebra S).comap s.chart.eval.range.val) := by
  simpa only [s.chartAlgebra_eq_subalgebra S] using
    s.chart.isHomogeneous_subalgebra g.toAddMonoidHom (chartExponents row S)

/-- Every upper cluster algebra is homogeneous inside the initial chart range for any cluster
grading. -/
theorem isHomogeneous_upperClusterAlgebra [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.SetLike.IsHomogeneous (s.chart.rangeGrading g.toAddMonoidHom)
      ((s.upperClusterAlgebra S).comap s.chart.eval.range.val) := by
  intro d x hx
  change (DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom) x d : B) ∈
    s.upperClusterAlgebra S
  rw [mem_upperClusterAlgebra]
  intro t ht
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  have hxU : (x : B) ∈ s.upperClusterAlgebra Set.univ :=
    s.upperClusterAlgebra_mono (Set.subset_univ S) hx
  rw [hw.coe_decompose_eq_of_mem_upperClusterAlgebra hg hxU d]
  let xt : t.chart.eval.range :=
    ⟨(x : B), t.chartAlgebra_univ_eq_range ▸
      s.upperClusterAlgebra_le_chartAlgebra ht Set.univ hxU⟩
  have hxt : xt ∈ (t.chartAlgebra S).comap t.chart.eval.range.val :=
    s.upperClusterAlgebra_le_chartAlgebra ht S hx
  exact isHomogeneous_chartAlgebra t (s.state.exchange.degreeMutationWord g w) S d hxt

/-- The grading of `s.upperClusterAlgebra S` induced by a degree map `g` on the initial chart. -/
noncomputable def upperClusterAlgebraGrading (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (S : Set {i : I // i ∉ Set.range row}) (d : H) : Submodule R (s.upperClusterAlgebra S) :=
  (s.chart.grade g.toAddMonoidHom d).comap (s.upperClusterAlgebra S).val.toLinearMap

/-- Unfolds `upperClusterAlgebraGrading`. -/
theorem upperClusterAlgebraGrading_def (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (S : Set {i : I // i ∉ Set.range row}) (d : H) :
    s.upperClusterAlgebraGrading g S d =
      (s.chart.grade g.toAddMonoidHom d).comap (s.upperClusterAlgebra S).val.toLinearMap :=
  (rfl)

/-- Membership in `upperClusterAlgebraGrading` is membership of the ambient element in
`s.chart.grade`. -/
@[simp]
theorem mem_upperClusterAlgebraGrading_iff (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (S : Set {i : I // i ∉ Set.range row}) {d : H} {x : s.upperClusterAlgebra S} :
    x ∈ s.upperClusterAlgebraGrading g S d ↔ (x : B) ∈ s.chart.grade g.toAddMonoidHom d :=
  (Iff.rfl)

instance instGradedMonoidUpperClusterAlgebraGrading (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (S : Set {i : I // i ∉ Set.range row}) :
    SetLike.GradedMonoid (s.upperClusterAlgebraGrading g S) where
  one_mem := by
    rw [mem_upperClusterAlgebraGrading_iff, Subalgebra.coe_one, ← Units.val_one,
      ← s.chart.monomial_zero, ← map_zero g.toAddMonoidHom]
    exact s.chart.monomial_mem_grade g.toAddMonoidHom 0
  mul_mem _ _ _ _ hx hy := s.chart.mul_mem_grade g.toAddMonoidHom hx hy

/-- A cluster grading decomposes every upper cluster algebra of `s` as an internal direct sum. -/
theorem isInternal_upperClusterAlgebraGrading [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.IsInternal (s.upperClusterAlgebraGrading g S) := by
  let hle : s.upperClusterAlgebra S ≤ s.chart.eval.range :=
    (s.upperClusterAlgebra_le_chartAlgebra_self S).trans (s.chartAlgebra_le_range S)
  let ι := Subalgebra.inclusion hle
  refine TauCeti.DirectSum.isInternal_comap (s.chart.rangeGrading g.toAddMonoidHom)
    (s.upperClusterAlgebraGrading g S) ι.toAddMonoidHom (Subalgebra.inclusion_injective hle)
    (fun _ x ↦ (s.mem_upperClusterAlgebraGrading_iff g S).trans
      (s.chart.mem_rangeGrading_iff g.toAddMonoidHom (x := ι x)).symm) fun d x ↦ ?_
  have hdec := isHomogeneous_upperClusterAlgebra hg S d
    (show ι x ∈ (s.upperClusterAlgebra S).comap s.chart.eval.range.val from x.property)
  exact ⟨⟨_, hdec⟩, rfl⟩

/-- The `GradedAlgebra` structure on `s.upperClusterAlgebra S` induced by a cluster grading. -/
@[instance_reducible]
noncomputable def upperClusterAlgebraGradedAlgebra [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    GradedAlgebra (s.upperClusterAlgebraGrading g S) :=
  (isInternal_upperClusterAlgebraGrading hg S).gradedAlgebra

/-- The grading of `s.clusterAlgebra S` induced by a degree map `g` on the initial chart. -/
noncomputable def clusterAlgebraGrading (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (S : Set {i : I // i ∉ Set.range row}) (d : H) : Submodule R (s.clusterAlgebra S) :=
  (s.chart.grade g.toAddMonoidHom d).comap (s.clusterAlgebra S).val.toLinearMap

/-- Unfolds `clusterAlgebraGrading`. -/
theorem clusterAlgebraGrading_def (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (S : Set {i : I // i ∉ Set.range row}) (d : H) :
    s.clusterAlgebraGrading g S d =
      (s.chart.grade g.toAddMonoidHom d).comap (s.clusterAlgebra S).val.toLinearMap :=
  (rfl)

/-- Membership in `clusterAlgebraGrading` is membership of the ambient element in
`s.chart.grade`. -/
@[simp]
theorem mem_clusterAlgebraGrading_iff (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (S : Set {i : I // i ∉ Set.range row}) {d : H} {x : s.clusterAlgebra S} :
    x ∈ s.clusterAlgebraGrading g S d ↔ (x : B) ∈ s.chart.grade g.toAddMonoidHom d :=
  (Iff.rfl)

instance instGradedMonoidClusterAlgebraGrading (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (S : Set {i : I // i ∉ Set.range row}) :
    SetLike.GradedMonoid (s.clusterAlgebraGrading g S) where
  one_mem := by
    rw [mem_clusterAlgebraGrading_iff, Subalgebra.coe_one, ← Units.val_one,
      ← s.chart.monomial_zero, ← map_zero g.toAddMonoidHom]
    exact s.chart.monomial_mem_grade g.toAddMonoidHom 0
  mul_mem _ _ _ _ hx hy := s.chart.mul_mem_grade g.toAddMonoidHom hx hy

/-- Whenever every cluster variable lies in the upper cluster algebra, every cluster algebra
lies inside the initial chart evaluation range. -/
theorem clusterAlgebra_le_range_of_clusterVariables_subset_upperClusterAlgebra
    {s : Seed c row u B} (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chart.eval.range := by
  refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j _ ↦ ?_⟩
  · exact s.chartAlgebra_univ_eq_range ▸
      s.upperClusterAlgebra_le_chartAlgebra_self Set.univ
        (hU (mutable_coordinate_mem_clusterVariables ht k))
  · exact ⟨QuantumTorus.monomial u s.form _, s.chart.eval_monomial _⟩
  · rw [s.chart.monomial_inv s.isAlt]
    exact ⟨QuantumTorus.monomial u s.form _, s.chart.eval_monomial _⟩

private theorem comap_clusterAlgebra_eq_adjoin (s : Seed c row u B)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    (s.clusterAlgebra S).comap s.chart.eval.range.val = Algebra.adjoin R
      (s.chart.eval.range.val ⁻¹' (s.clusterVariables ∪
        Set.range (fun j : {i : I // i ∉ Set.range row} ↦
          (s.chart.monomial (Finsupp.single j.val 1) : B)) ∪
        (fun j : {i : I // i ∉ Set.range row} ↦
          (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B)) '' S)) := by
  let hle := clusterAlgebra_le_range_of_clusterVariables_subset_upperClusterAlgebra hU S
  refine le_antisymm (fun x hx ↦ ?_) (Algebra.adjoin_le fun x hx ↦ ?_)
  · have hmap : s.clusterAlgebra S ≤ (Algebra.adjoin R (s.chart.eval.range.val ⁻¹'
        (s.clusterVariables ∪
          Set.range (fun j : {i : I // i ∉ Set.range row} ↦
            (s.chart.monomial (Finsupp.single j.val 1) : B)) ∪
          (fun j : {i : I // i ∉ Set.range row} ↦
            (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B)) '' S))).map
        s.chart.eval.range.val := by
      refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
      · have hmem : (t.chart.monomial (Finsupp.single (row k) 1) : B) ∈ s.chart.eval.range :=
          hle (mutable_coordinate_mem_clusterAlgebra ht S k)
        exact ⟨⟨_, hmem⟩, Algebra.subset_adjoin
          (Or.inl (Or.inl (mutable_coordinate_mem_clusterVariables ht k))), rfl⟩
      · have hmem : (s.chart.monomial (Finsupp.single j.val 1) : B) ∈ s.chart.eval.range :=
          hle (s.frozen_coordinate_mem_clusterAlgebra S j)
        exact ⟨⟨_, hmem⟩, Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)), rfl⟩
      · have hmem : (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈
            s.chart.eval.range := hle (s.inv_frozen_mem_clusterAlgebra S hj)
        exact ⟨⟨_, hmem⟩, Algebra.subset_adjoin (Or.inr ⟨j, hj, rfl⟩), rfl⟩
    obtain ⟨y, hy, hyx⟩ := hmap hx
    exact Subtype.ext hyx ▸ hy
  · simp only [Set.mem_preimage, Set.mem_union, Set.mem_range, Set.mem_image,
      mem_clusterVariables_iff] at hx
    rcases hx with (⟨t, ht, k, htx⟩ | ⟨j, hj⟩) | ⟨j, hjS, hj⟩
    · change s.chart.eval.range.val x ∈ s.clusterAlgebra S
      rw [htx]
      exact mutable_coordinate_mem_clusterAlgebra ht S k
    · change s.chart.eval.range.val x ∈ s.clusterAlgebra S
      rw [← hj]
      exact s.frozen_coordinate_mem_clusterAlgebra S j
    · change s.chart.eval.range.val x ∈ s.clusterAlgebra S
      rw [← hj]
      exact s.inv_frozen_mem_clusterAlgebra S hjS

/-- Whenever every cluster variable lies in the upper cluster algebra, the cluster algebra is
homogeneous inside the initial chart range for any cluster grading. -/
theorem isHomogeneous_clusterAlgebra_of_subset [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.SetLike.IsHomogeneous (s.chart.rangeGrading g.toAddMonoidHom)
      ((s.clusterAlgebra S).comap s.chart.eval.range.val) := by
  rw [s.comap_clusterAlgebra_eq_adjoin hU S]
  refine Algebra.isHomogeneous_adjoin fun x hx ↦ ?_
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_range, Set.mem_image,
    mem_clusterVariables_iff] at hx
  rcases hx with (⟨t, ht, k, htx⟩ | ⟨j, hj⟩) | ⟨j, _, hj⟩
  · obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
    refine ⟨s.state.exchange.degreeMutationWord g w (Finsupp.single (row k) 1), ?_⟩
    rw [s.chart.mem_rangeGrading_iff]
    change s.chart.eval.range.val x ∈ _
    rw [htx, hw.mem_grade_iff_of_mem_upperClusterAlgebra hg
      (hU (mutable_coordinate_mem_clusterVariables ht k))]
    exact t.chart.monomial_mem_grade _ _
  · refine ⟨g (Finsupp.single j.val 1), ?_⟩
    rw [s.chart.mem_rangeGrading_iff]
    change s.chart.eval.range.val x ∈ _
    rw [← hj]
    exact s.chart.monomial_mem_grade g.toAddMonoidHom _
  · refine ⟨g (-Finsupp.single j.val 1), ?_⟩
    rw [s.chart.mem_rangeGrading_iff]
    change s.chart.eval.range.val x ∈ _
    rw [← hj, s.chart.monomial_inv s.isAlt]
    exact s.chart.monomial_mem_grade g.toAddMonoidHom _

/-- Whenever every cluster variable lies in the upper cluster algebra, a cluster grading
decomposes `s.clusterAlgebra S` as an internal direct sum. -/
theorem isInternal_clusterAlgebraGrading_of_subset [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.IsInternal (s.clusterAlgebraGrading g S) := by
  let hle := clusterAlgebra_le_range_of_clusterVariables_subset_upperClusterAlgebra hU S
  let ι := Subalgebra.inclusion hle
  refine TauCeti.DirectSum.isInternal_comap (s.chart.rangeGrading g.toAddMonoidHom)
    (s.clusterAlgebraGrading g S) ι.toAddMonoidHom (Subalgebra.inclusion_injective hle)
    (fun _ x ↦ (s.mem_clusterAlgebraGrading_iff g S).trans
      (s.chart.mem_rangeGrading_iff g.toAddMonoidHom (x := ι x)).symm) fun d x ↦ ?_
  have hdec := isHomogeneous_clusterAlgebra_of_subset hg hU S d
    (show ι x ∈ (s.clusterAlgebra S).comap s.chart.eval.range.val from x.property)
  exact ⟨⟨_, hdec⟩, rfl⟩

/-- The `GradedAlgebra` structure on `s.clusterAlgebra S` induced by a cluster grading when
the Laurent property holds. -/
@[instance_reducible]
noncomputable def clusterAlgebraGradedAlgebraOfSubset [DecidableEq H] {s : Seed c row u B}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (S : Set {i : I // i ∉ Set.range row}) :
    GradedAlgebra (s.clusterAlgebraGrading g S) :=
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
  induction h generalizing g with
  | nil =>
    rw [ExchangeMatrix.degreeMutationWord_nil]
    exact BasedChart.monomial_mem_grade _ g.toAddMonoidHom a
  | @cons x y z k w hxy hyz ih =>
    have h_ex : y.state.exchange = x.state.exchange.mutation k := by
      rw [hxy.state_eq, ExchangeData.mutation_exchange]
    rw [ExchangeMatrix.degreeMutationWord_cons, ← h_ex]
    have hmem : (z.chart.monomial a : D) ∈
        y.chart.grade (x.state.exchange.degreeMutation k g).toAddMonoidHom _ :=
      ih (hg.mutation hxy)
    have hrange : (z.chart.monomial a : D) ∈ x.chart.eval.range :=
      x.chartAlgebra_univ_eq_range ▸
        (hxy.step.reachable.trans hyz.reachable).monomial_mem_chartAlgebra ha
    exact hxy.mem_grade_of_mem_range g (hg.apply k) hrange hmem

/-- Over a division ring, every reachable coordinate is homogeneous in the initial chart, with
degree given by `degreeMutationWord`. -/
theorem IsMutationWord.coordinate_mem_grade {s t : Seed c row u D} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : D) ∈
      s.chart.grade g.toAddMonoidHom
        (s.state.exchange.degreeMutationWord g w (Finsupp.single i 1)) :=
  h.monomial_mem_grade hg fun k ↦ by
    rw [Finsupp.single_apply]
    split <;> decide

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
  rw [← s.chart.mem_grade_iff_eval_mem, s.chart.eval_laurentExpansion]
  exact h.monomial_mem_grade hg ha

/-- Over a division ring, the unique finite Laurent representative of any reachable coordinate is
homogeneous of its transported degree in the initial quantum torus. -/
theorem IsMutationWord.laurentExpansion_coordinate_mem_grade {s t : Seed c row u D} {w : List K}
    (h : s.IsMutationWord w t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (i : I) :
    s.chart.laurentExpansion
        ⟨t.chart.monomial (Finsupp.single i 1),
          s.chartAlgebra_univ_eq_range ▸ h.reachable.coordinate_mem_chartAlgebra i⟩ ∈
      TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutationWord g w (Finsupp.single i 1)) := by
  simpa only using h.laurentExpansion_monomial_mem_grade hg (a := Finsupp.single i 1) fun k ↦ by
    rw [Finsupp.single_apply]
    split <;> decide

/-- Over a division ring, every cluster variable belongs to the upper cluster algebra with all
frozen coordinates inverted. -/
theorem clusterVariables_subset_upperClusterAlgebra_univ (s : Seed c row u D) :
    s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ := by
  rintro _ h
  obtain ⟨t, ht, k, rfl⟩ := mem_clusterVariables_iff.mp h
  change (t.chart.monomial (Finsupp.single (row k) 1) : D) ∈ s.upperClusterAlgebra Set.univ
  rw [mem_upperClusterAlgebra]
  intro v hv
  exact (hv.symm.trans ht).coordinate_mem_chartAlgebra (row k)

/-- Over a division ring, every cluster grading decomposes every cluster algebra of `s` as an
internal direct sum. -/
theorem isInternal_clusterAlgebraGrading [DecidableEq H] {s : Seed c row u D}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    DirectSum.IsInternal (s.clusterAlgebraGrading g S) :=
  isInternal_clusterAlgebraGrading_of_subset hg s.clusterVariables_subset_upperClusterAlgebra_univ S

/-- Over a division ring, the `GradedAlgebra` structure on `s.clusterAlgebra S` induced by a
cluster grading. -/
@[instance_reducible]
noncomputable def clusterAlgebraGradedAlgebra [DecidableEq H] {s : Seed c row u D}
    {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) (S : Set {i : I // i ∉ Set.range row}) :
    GradedAlgebra (s.clusterAlgebraGrading g S) :=
  (isInternal_clusterAlgebraGrading hg S).gradedAlgebra

end DivisionRing

section Principal

variable {𝕂 R K B' D : Type*} [CommMonoidWithZero 𝕂] [Fintype K] [DecidableEq K]

/-- The initial principal degree map is a cluster grading for every binary seed whose extended
exchange matrix is `E.principalExtension`. -/
theorem isGrading_principalDegree [CommSemiring R] [Semiring B'] [Algebra R B']
    {c : CoefficientSystem 𝕂 R} {u : Rˣ} {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u B'}
    (hE : s.state.exchange = E.principalExtension) (hb : s.state.IsBinary) :
    s.IsGrading (E.principalDegree []) := by
  rw [isGrading_iff_of_isBinary hb]
  intro k
  simpa only [hE, ExchangeMatrix.mutationWord_nil] using E.principalDegree_column_eq_zero [] k

/-- Over a division ring, every mutable coordinate reached from a binary seed with principal
extension `E.principalExtension` is homogeneous of degree equal to its `g`-vector. -/
theorem IsMutationWord.principal_coordinate_mem_grade [CommRing R] [DivisionRing D] [Algebra R D]
    {c : CoefficientSystem 𝕂 R} {u : Rˣ} {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s t : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u D}
    (hE : s.state.exchange = E.principalExtension) (hb : s.state.IsBinary)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single (Sum.inl j) 1) : D) ∈
      s.chart.grade (E.principalDegree []).toAddMonoidHom ((E.gMatrix w).col j) := by
  have hmem := h.coordinate_mem_grade (isGrading_principalDegree hE hb) (Sum.inl j)
  have hdeg : s.state.exchange.degreeMutationWord (E.principalDegree []) w =
      E.principalDegree w := by
    rw [hE]
    clear h hmem
    induction w using List.reverseRecOn with
    | nil => exact ExchangeMatrix.degreeMutationWord_nil _ _
    | append_singleton w k ih =>
      rw [ExchangeMatrix.degreeMutationWord_append, ih, ExchangeMatrix.degreeMutationWord_cons,
        ExchangeMatrix.degreeMutationWord_nil, ExchangeMatrix.principalDegree_append_singleton]
  rwa [hdeg, ← E.gMatrix_col w j] at hmem

/-- Over a division ring, the finite Laurent expansion of a mutable coordinate reached from a
binary seed with principal extension is homogeneous of degree equal to its `g`-vector. -/
theorem IsMutationWord.principal_laurentExpansion_mem_grade [CommRing R] [DivisionRing D]
    [Algebra R D] {c : CoefficientSystem 𝕂 R} {u : Rˣ}
    {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s t : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u D}
    (hE : s.state.exchange = E.principalExtension) (hb : s.state.IsBinary)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    s.chart.laurentExpansion
        ⟨t.chart.monomial (Finsupp.single (Sum.inl j) 1),
          s.chartAlgebra_univ_eq_range ▸ h.reachable.coordinate_mem_chartAlgebra (Sum.inl j)⟩ ∈
      TwistedMonoidAlgebra.gradeByAddHom R (K ⊕ K →₀ ℤ) (QuantumTorus.factorSet u s.form)
        (E.principalDegree []).toAddMonoidHom ((E.gMatrix w).col j) := by
  rw [← s.chart.mem_grade_iff_eval_mem, s.chart.eval_laurentExpansion]
  exact h.principal_coordinate_mem_grade hE hb j

/-- The initial principal degree map is a cluster grading for `principalQuantum E`. -/
theorem isGrading_principalQuantum (E : ExchangeMatrix (Function.Embedding.refl K)) :
    (principalQuantum E).IsGrading (E.principalDegree []) :=
  isGrading_principalDegree (by simp) (by simp)

/-- Every mutable coordinate reached from `principalQuantum E` is homogeneous in the initial
quantum chart of degree equal to its `g`-vector. -/
theorem IsMutationWord.principalQuantum_coordinate_mem_grade
    {E : ExchangeMatrix (Function.Embedding.refl K)}
    {t} {w : List K} (h : (principalQuantum E).IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single (Sum.inl j) 1)).val ∈
      (principalQuantum E).chart.grade (E.principalDegree []).toAddMonoidHom
        ((E.gMatrix w).col j) :=
  h.principal_coordinate_mem_grade (by simp) (by simp) j

end Principal

end TauCeti.Seed
