/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Grading.Word
public import TauCeti.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Homogeneous lifts along cluster realizations

Given an injective algebra homomorphism `ι : A →ₐ[R] B` into a graded algebra `𝒜` over `R`, if
the initial coordinates of a seed `s` lift to homogeneous elements of `𝒜` of the degrees assigned
by a cluster grading `g`, then every reachable coordinate and every selected frozen inverse that
lies in the image of `ι` lifts to a homogeneous element of `𝒜` of its transported degree.

Consequently, whenever the Laurent property holds (in particular over any division ring), the
realization homomorphism `Seed.realizeClusterAlgebra` is homogeneous and defines a `GradedAlgHom`
into `𝒜`.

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
/-- If every initial coordinate of `s` lifts to a homogeneous element of `𝒜` of degree `g eᵢ`,
then every initial monomial with nonnegative exponents lifts to a homogeneous element of `𝒜` of
degree `g a`. -/
theorem exists_mem_grade_of_nonneg (s : Seed c row u B) {𝒜 : H → Submodule R A}
    [SetLike.GradedMonoid 𝒜] (ι : A →ₐ[R] B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    {a : I →₀ ℤ} (ha : ∀ i, 0 ≤ a i) :
    ∃ x ∈ 𝒜 (g a), ι x = (s.chart.monomial a : B) := by
  have hsingle (i : I) : ∃ x ∈ 𝒜 (g (Finsupp.single i (a i))),
      ι x = (s.chart.monomial (Finsupp.single i (a i)) : B) := by
    obtain ⟨x, hx, hxe⟩ := hcoord i
    refine ⟨x ^ (a i).toNat, ?_, ?_⟩
    · have hsmul : (a i).toNat • g (Finsupp.single i 1) = g (Finsupp.single i (a i)) := by
        rw [← map_nsmul, Finsupp.smul_single, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (ha i)]
      simpa only [hsmul] using SetLike.pow_mem_graded (a i).toNat hx
    · rw [map_pow, hxe, s.chart.val_monomial_pow s.isAlt, Finsupp.smul_single, nsmul_eq_mul,
        mul_one, Int.toNat_of_nonneg (ha i)]
  have hfin : ∀ F : Finset I,
      ∃ x ∈ 𝒜 (g (∑ i ∈ F, Finsupp.single i (a i))),
        ι x = (s.chart.monomial (∑ i ∈ F, Finsupp.single i (a i)) : B) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      refine ⟨1, ?_, by rw [Finset.sum_empty, map_one, ← Units.val_one, s.chart.monomial_zero]⟩
      simpa only [Finset.sum_empty, map_zero] using SetLike.one_mem_graded 𝒜
    | insert i F hi ih =>
      obtain ⟨y, hy, hye⟩ := ih
      obtain ⟨z, hz, hze⟩ := hsingle i
      let b := ∑ j ∈ F, Finsupp.single j (a j)
      let d := Finsupp.single i (a i)
      refine ⟨(((u ^ s.form d b)⁻¹ : Rˣ) : R) • (z * y), ?_, ?_⟩
      · rw [Finset.sum_insert hi, map_add]
        exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded hz hy)
      · rw [Finset.sum_insert hi, map_smul, map_mul, hze, hye, s.chart.val_monomial_mul,
          smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  simpa only [Finsupp.univ_sum_single] using hfin Finset.univ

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
  have hg_col : g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)) = 0 := by
    simpa only [ExchangeData.dividedColumnVector_def] using hg
  have hlift (l : terms) : ∃ z ∈ 𝒜 (g e + g' e),
      ι z = (s.chart.monomial (e + s.state.exchangeExponent k l) : B) := by
    have hl := Nat.lt_succ_iff.mp (Finset.mem_range.mp l.property)
    have hdeg : g (e + s.state.exchangeExponent k l) = g e + g' e := by
      rw [map_add, s.apply_exchangeExponent_eq_degreeMutation g k hg_col hl]
    rw [← hdeg]
    exact s.exists_mem_grade_of_nonneg ι g hcoord fun i ↦ by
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

/-- If the coordinate `j` lifts to a homogeneous element of `𝒜` and its inverse lies in
`ι.range`, then its inverse lifts to a homogeneous element of opposite degree. -/
theorem exists_mem_grade_inv_coordinate (s : Seed c row u B) {𝒜 : H → Submodule R A}
    [GradedAlgebra 𝒜] (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) {j : I}
    (hcoord : ∃ x ∈ 𝒜 (g (Finsupp.single j 1)),
      ι x = (s.chart.monomial (Finsupp.single j 1) : B))
    (hj : (((s.chart.monomial (Finsupp.single j 1))⁻¹ : Bˣ) : B) ∈ ι.range) :
    ∃ x ∈ 𝒜 (g (-Finsupp.single j 1)),
      ι x = (((s.chart.monomial (Finsupp.single j 1))⁻¹ : Bˣ) : B) := by
  obtain ⟨y, hy⟩ := ι.mem_range.mp hj
  obtain ⟨xj, hxj_mem, hxj_eq⟩ := hcoord
  have hmul : xj * y = 1 := hι <| by
    rw [map_mul, hxj_eq, hy, Units.mul_inv, map_one]
  have hone : xj * y ∈ 𝒜 (g (Finsupp.single j 1) + g (-Finsupp.single j 1)) := by
    rw [← map_add, add_neg_cancel, map_zero, hmul]
    exact SetLike.one_mem_graded 𝒜
  exact ⟨y, TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft 𝒜 hxj_mem
    (mem_nonZeroDivisors_of_injective (f := ι) hι
      (hxj_eq.symm ▸ (s.chart.monomial (Finsupp.single j 1)).isUnit.mem_nonZeroDivisors :
        ι xj ∈ nonZeroDivisors B)).1 hone, hy⟩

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
    (s.clusterAlgebra S).grading (s.chart.grade g.toAddMonoidHom) →ₐᵍ[R] 𝒜 := by
  letI := clusterAlgebraGradedAlgebraOfSubset hg hU S
  let φ := s.realizeClusterAlgebra S ι hι hvar
    (frozenCoordinate_mem_range_of_exists_mem_grade hcoord) hinv
  refine GradedAlgHom.ofAdjoinRangeEqTop φ
    (s.adjoin_clusterGen_eq_top S) (s.clusterGen_mem_grade hg hU S) ?_
  intro i
  suffices ∃ a ∈ 𝒜 (s.clusterGenDegree S g i), ι a = (s.clusterGen S i : B) by
    obtain ⟨a, ha, hae⟩ := this
    have heq : φ (s.clusterGen S i) = a := hι (by
      simpa only [φ, apply_realizeClusterAlgebra] using hae.symm)
    exact heq ▸ ha
  rcases i with ⟨⟨⟨w, t⟩, hw⟩, k⟩ | j | j
  · simpa only [coe_clusterGen_mutable, clusterGenDegree_mutable] using
      hw.exists_mem_grade_coordinate ι hι hg hvar hcoord (row k)
  · simpa only [coe_clusterGen_frozen, clusterGenDegree_frozen] using hcoord j.val
  · simpa only [coe_clusterGen_frozen_inv, clusterGenDegree_frozen_inv] using
      s.exists_mem_grade_inv_coordinate ι hι g (hcoord j.val.val) (hinv j.val j.property)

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
  apply AlgHom.ext
  intro x
  simp only [realizeClusterAlgebraGradedOfSubset, GradedAlgHom.coe_toAlgHom,
    GradedAlgHom.coe_ofAdjoinRangeEqTop]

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

end DivisionRing

end TauCeti.Seed
