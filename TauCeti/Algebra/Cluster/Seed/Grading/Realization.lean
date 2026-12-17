/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Grading.Word
public import TauCeti.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Units

/-!
# Homogeneous lifts along cluster realizations

Let `ι : A →ₐ[R] B` be an injective algebra homomorphism from an algebra `A` graded by `𝒜`.
Suppose that the initial coordinates of a seed `s` lift to homogeneous elements of the degrees
assigned by a cluster grading `g`. If all cluster variables lie in `ι.range`, the coordinates
along each admitted mutation word lift to homogeneous elements of the transported degrees.
A selected frozen inverse in `ι.range` lifts in the negative of its coordinate's degree.

If all selected frozen inverses are in `ι.range` and the Laurent property holds (in particular
over any division ring), the realization `Seed.realizeClusterAlgebra` defines a `GradedAlgHom`
into `A`.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §§4–6.
-/

public section

open nonZeroDivisors

namespace TauCeti.Seed

section Lifts

variable {𝕂 R I K A B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [AddCommGroup H] [DecidableEq H] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

omit [DecidableEq H] in
/-- The product of the selected coordinate with its exchange element has a homogeneous lift
of degree equal to the sum of the old and transported coordinate degrees. -/
theorem exists_mem_grade_mul_exchangeElement (s : Seed c row u B) (k : K)
    {𝒜 : H → Submodule R A} [SetLike.GradedMonoid 𝒜]
    (ι : A →ₐ[R] B) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : g (s.state.dividedColumnVector k) = 0)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B)) :
    ∃ z ∈ 𝒜 (g (Finsupp.single (row k) 1) +
        s.state.exchange.degreeMutation k g (Finsupp.single (row k) 1)),
      ι z = (s.chart.monomial (Finsupp.single (row k) 1) : B) * s.exchangeElement k := by
  let e : I →₀ ℤ := Finsupp.single (row k) 1
  let g' := s.state.exchange.degreeMutation k g
  let terms := Finset.range ((s.state.polynomial k).degree + 1)
  have hlift (l : terms) : ∃ z ∈ 𝒜 (g e + g' e),
      ι z = (s.chart.monomial (e + s.state.exchangeExponent k l) : B) := by
    have hl := Nat.lt_succ_iff.mp (Finset.mem_range.mp l.property)
    have hdeg : g (e + s.state.exchangeExponent k l) = g e + g' e := by
      rw [map_add, s.apply_exchangeExponent_eq_degreeMutation g k hg hl]
    rw [← hdeg]
    exact s.chart.exists_mem_grade_of_nonneg s.isAlt ι g hcoord fun i ↦ by
      simpa only [add_comm e] using s.state.exchangeExponent_add_single_nonneg k l i
  choose z hz_mem hz_eq using hlift
  refine ⟨∑ l ∈ terms.attach,
    (c.toScalar ((s.state.polynomial k).coeff l) *
      ((u ^ s.form e (s.state.exchangeExponent k l) : Rˣ) : R)) • z l,
    Submodule.sum_mem _ (fun l _ ↦ Submodule.smul_mem _ _ (hz_mem l)), ?_⟩
  rw [s.exchangeElement_def, Finset.mul_sum, map_sum]
  conv_rhs => rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, hz_eq, Algebra.mul_smul_comm, s.chart.val_monomial_mul, smul_smul]

/-- Along a single seed mutation, if every initial coordinate of `s` lifts to a homogeneous element
of `𝒜` and the new coordinate lies in `ι.range`, then every coordinate of `t` lifts to a
homogeneous element of `𝒜` of its transported degree. -/
theorem IsMutation.exists_mem_grade_coordinate [DecidableEq K] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] B) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H}
    (hg : g (s.state.dividedColumnVector k) = 0)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    (htk : (t.chart.monomial (Finsupp.single (row k) 1) : B) ∈ ι.range) :
    ∀ i : I, ∃ x ∈ 𝒜 (s.state.exchange.degreeMutation k g (Finsupp.single i 1)),
      ι x = (t.chart.monomial (Finsupp.single i 1) : B) := by
  intro i
  obtain rfl | hi := eq_or_ne i (row k)
  · obtain ⟨y, hy⟩ := ι.mem_range.mp htk
    obtain ⟨xk, hxk_mem, hxk_eq⟩ := hcoord (row k)
    obtain ⟨z, hz_mem, hz_eq⟩ := s.exists_mem_grade_mul_exchangeElement k ι hg hcoord
    have hxy : xk * y = z := hι <| by
      rw [map_mul, hxk_eq, hy, h.coordinate_eq, hz_eq]
    refine ⟨y, ?_, hy⟩
    exact TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft 𝒜 hxk_mem
      (mem_nonZeroDivisors_of_injective (f := ι) hι
        (hxk_eq.symm ▸ (s.chart.monomial (Finsupp.single (row k) 1)).isUnit.mem_nonZeroDivisors :
          ι xk ∈ nonZeroDivisors B)).1
      (hxy ▸ hz_mem)
  · rw [h.coordinate_eq_of_ne i hi, ExchangeMatrix.degreeMutation_single_of_ne _ _ _ hi]
    exact hcoord i

/-- Along any admitted mutation word, if every initial coordinate of `s` lifts to a homogeneous
element of `𝒜` and all cluster variables lie in `ι.range`, then every coordinate of `t` lifts to
a homogeneous element of `𝒜` of degree `degreeMutationWord g w (Finsupp.single i 1)`. -/
theorem IsMutationWord.exists_mem_grade_coordinate [DecidableEq K] {s t : Seed c row u B}
    {w : List K} (h : s.IsMutationWord w t) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] B) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B)) :
    ∀ i : I, ∃ x ∈ 𝒜 (s.state.exchange.degreeMutationWord g w (Finsupp.single i 1)),
      ι x = (t.chart.monomial (Finsupp.single i 1) : B) := by
  induction h generalizing g with
  | nil =>
    simpa only [ExchangeMatrix.degreeMutationWord_nil] using hcoord
  | @cons a b v k w hab _ ih =>
    rw [ExchangeMatrix.degreeMutationWord_cons, ← hab.exchange_eq]
    refine ih (hg.mutation hab) (fun x hx ↦ hvar ?_) ?_
    · exact (hab.step.reachable.clusterVariables_eq ▸ hx)
    · exact hab.exists_mem_grade_coordinate ι hι ((a.isGrading_iff g).mp hg k) hcoord
        (hvar (mutable_coordinate_mem_clusterVariables hab.step.reachable k))

end Lifts

section GradedHom

variable {𝕂 R I K A B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [AddCommGroup H] [DecidableEq H] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

omit [DecidableEq K] [DecidableEq H] in
/-- Homogeneous lifts of the initial coordinates place every frozen coordinate in the image. -/
theorem frozenCoordinate_mem_range_of_exists_mem_grade {s : Seed c row u B}
    {𝒜 : H → Submodule R A} {ι : A →ₐ[R] B} {g : (I →₀ ℤ) →ₗ[ℤ] H}
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    (j : {i : I // i ∉ Set.range row}) :
    (s.chart.monomial (Finsupp.single j.val 1) : B) ∈ ι.range := by
  obtain ⟨a, _, ha⟩ := hcoord j.val
  exact ⟨a, ha⟩

private theorem realizeClusterAlgebra_clusterGen_mem_grade {s : Seed c row u B}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] B) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ ι.range)
    (i : s.ClusterGenIndex S) :
    s.realizeClusterAlgebra S ι hι hvar (frozenCoordinate_mem_range_of_exists_mem_grade hcoord)
      hinv (s.clusterGen S i) ∈ 𝒜 (s.clusterGenDegree S g i) := by
  suffices ∃ a ∈ 𝒜 (s.clusterGenDegree S g i), ι a = (s.clusterGen S i : B) by
    obtain ⟨a, ha, hae⟩ := this
    have heq := s.realizeClusterAlgebra_eq_of_apply_eq S ι hι hvar
      (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv hae
    exact heq ▸ ha
  cases i with
  | mutable hw k =>
    simpa only [coe_clusterGen_mutable, clusterGenDegree_mutable] using
      hw.exists_mem_grade_coordinate ι hι hg hvar hcoord (row k)
  | frozen j => simpa only [coe_clusterGen_frozen, clusterGenDegree_frozen] using hcoord j.val
  | frozenInv j =>
    simpa only [coe_clusterGen_frozenInv, clusterGenDegree_frozenInv, map_neg] using
      (s.chart.monomial (Finsupp.single j.val.val 1)).exists_mem_graded_inv_of_mem_range
        (𝒜 := 𝒜) ι hι (hcoord j.val.val) (hinv j.val j.property)

/-- When every cluster variable lies in the upper cluster algebra and every initial coordinate lifts
to a homogeneous element of `𝒜`, `s.realizeClusterAlgebra` upgrades to a `GradedAlgHom`. -/
noncomputable def realizeClusterAlgebraGradedOfSubset {s : Seed c row u B}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] B) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ ι.range) :
    letI := clusterAlgebraGradedAlgebraOfSubset hg hU S
    (s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom) →ₐᵍ[R] 𝒜 :=
  letI := clusterAlgebraGradedAlgebraOfSubset hg hU S
  GradedAlgHom.ofAdjoinRangeEqTop
    (s.realizeClusterAlgebra S ι hι hvar
      (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv)
    (s.adjoin_clusterGen_eq_top S) (s.clusterGen_mem_grade hg hU S)
    (realizeClusterAlgebra_clusterGen_mem_grade S ι hι hg hvar hcoord hinv)

/-- The underlying algebra homomorphism of `realizeClusterAlgebraGradedOfSubset` is
`realizeClusterAlgebra`. -/
@[simp]
theorem toAlgHom_realizeClusterAlgebraGradedOfSubset {s : Seed c row u B}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] B) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ ι.range) :
    letI := clusterAlgebraGradedAlgebraOfSubset hg hU S
    (s.realizeClusterAlgebraGradedOfSubset S ι hι hg hU hvar hcoord hinv).toAlgHom =
      s.realizeClusterAlgebra S ι hι hvar
        (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv := by
  let := clusterAlgebraGradedAlgebraOfSubset hg hU S
  apply DFunLike.coe_injective
  rw [GradedAlgHom.coe_toAlgHom]
  exact GradedAlgHom.coe_ofAdjoinRangeEqTop ..

/-- The graded realization acts by the underlying realization homomorphism. -/
@[simp]
theorem realizeClusterAlgebraGradedOfSubset_apply {s : Seed c row u B}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] B) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ ι.range)
    (x : s.clusterAlgebra S) :
    letI := clusterAlgebraGradedAlgebraOfSubset hg hU S
    s.realizeClusterAlgebraGradedOfSubset S ι hι hg hU hvar hcoord hinv x =
      s.realizeClusterAlgebra S ι hι hvar
        (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv x :=
  DFunLike.congr_fun
    (s.toAlgHom_realizeClusterAlgebraGradedOfSubset S ι hι hg hU hvar hcoord hinv) x

/-- When every cluster variable lies in the upper cluster algebra and every initial coordinate lifts
to a homogeneous element of `𝒜`, the realization homomorphism `s.realizeClusterAlgebra` preserves
grades. -/
theorem realizeClusterAlgebra_mem_grade_of_subset {s : Seed c row u B}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] B) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hU : s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ ι.range)
    {d : H} {x : s.clusterAlgebra S}
    (hx : x ∈ (s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom) d) :
    s.realizeClusterAlgebra S ι hι hvar
      (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv x ∈ 𝒜 d := by
  let := clusterAlgebraGradedAlgebraOfSubset hg hU S
  rw [← s.toAlgHom_realizeClusterAlgebraGradedOfSubset S ι hι hg hU hvar hcoord hinv,
    GradedAlgHom.coe_toAlgHom]
  exact (s.realizeClusterAlgebraGradedOfSubset S ι hι hg hU hvar hcoord hinv).map_mem hx

end GradedHom

section DivisionRing

variable {𝕂 R I K A D H : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring A] [Algebra R A] [DivisionRing D] [Algebra R D]
  [AddCommGroup H] [DecidableEq H] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Over a division ring, if every initial coordinate lifts to a homogeneous element of `𝒜`, the
realization homomorphism `s.realizeClusterAlgebra` preserves grades. -/
theorem realizeClusterAlgebra_mem_grade {s : Seed c row u D}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] D) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : D))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D) ∈ ι.range)
    {d : H} {x : s.clusterAlgebra S}
    (hx : x ∈ (s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom) d) :
    s.realizeClusterAlgebra S ι hι hvar
      (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv x ∈ 𝒜 d :=
  s.realizeClusterAlgebra_mem_grade_of_subset S ι hι hg
    s.clusterVariables_subset_upperClusterAlgebra_univ hvar hcoord hinv hx

/-- Over a division ring, if every initial coordinate lifts to a homogeneous element of `𝒜`,
`s.realizeClusterAlgebra` upgrades to a `GradedAlgHom`. -/
noncomputable def realizeClusterAlgebraGraded {s : Seed c row u D}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] D) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : D))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D) ∈ ι.range) :
    letI :=
      clusterAlgebraGradedAlgebraOfSubset hg s.clusterVariables_subset_upperClusterAlgebra_univ S
    (s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom) →ₐᵍ[R] 𝒜 :=
  s.realizeClusterAlgebraGradedOfSubset S ι hι hg
    s.clusterVariables_subset_upperClusterAlgebra_univ hvar hcoord hinv

/-- Over a division ring, the underlying algebra homomorphism of `realizeClusterAlgebraGraded` is
`realizeClusterAlgebra`. -/
@[simp]
theorem toAlgHom_realizeClusterAlgebraGraded {s : Seed c row u D}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] D) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : D))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D) ∈ ι.range) :
    letI :=
      clusterAlgebraGradedAlgebraOfSubset hg s.clusterVariables_subset_upperClusterAlgebra_univ S
    (s.realizeClusterAlgebraGraded S ι hι hg hvar hcoord hinv).toAlgHom =
      s.realizeClusterAlgebra S ι hι hvar
        (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv :=
  s.toAlgHom_realizeClusterAlgebraGradedOfSubset S ι hι hg
    s.clusterVariables_subset_upperClusterAlgebra_univ hvar hcoord hinv

/-- Over a division ring, the graded realization acts by the underlying realization homomorphism. -/
@[simp]
theorem realizeClusterAlgebraGraded_apply {s : Seed c row u D}
    (S : Set {i : I // i ∉ Set.range row}) {𝒜 : H → Submodule R A} [GradedAlgebra 𝒜]
    (ι : A →ₐ[R] D) (hι : Function.Injective ι) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (hvar : s.clusterVariables ⊆ ι.range)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : D))
    (hinv : ∀ j ∈ S, (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Dˣ) : D) ∈ ι.range)
    (x : s.clusterAlgebra S) :
    letI :=
      clusterAlgebraGradedAlgebraOfSubset hg s.clusterVariables_subset_upperClusterAlgebra_univ S
    s.realizeClusterAlgebraGraded S ι hι hg hvar hcoord hinv x =
      s.realizeClusterAlgebra S ι hι hvar
        (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv x :=
  DFunLike.congr_fun
    (s.toAlgHom_realizeClusterAlgebraGraded S ι hι hg hvar hcoord hinv) x

end DivisionRing

end TauCeti.Seed
