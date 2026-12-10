/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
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

/-- If every initial coordinate of `s` lifts to a homogeneous element of `𝒜` of degree `g eᵢ`,
then every initial monomial with nonnegative exponents lifts to a homogeneous element of `𝒜` of
degree `g a`. -/
theorem exists_mem_grade_of_nonneg (s : Seed c row u B) {𝒜 : H → Submodule R A}
    [GradedAlgebra 𝒜] (ι : A →ₐ[R] B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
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

private theorem mem_nonZeroDivisorsLeft_of_injective_eq_unit (s : Seed c row u B)
    (ι : A →ₐ[R] B) (hι : Function.Injective ι) {x : A} {e : I →₀ ℤ}
    (hx : ι x = (s.chart.monomial e : B)) :
    x ∈ nonZeroDivisorsLeft A :=
  (mem_nonZeroDivisorsLeft_iff A).mpr fun y hy ↦ hι <| by
    have hmul : (s.chart.monomial e : B) * ι y = (s.chart.monomial e : B) * 0 := by
      rw [← hx, ← map_mul, hy, map_zero, mul_zero]
    rw [map_zero]
    exact (s.chart.monomial e).mul_right_inj.mp hmul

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
  · obtain ⟨y, hy⟩ := htk
    change ι y = (t.chart.monomial (Finsupp.single (row k) 1) : B) at hy
    obtain ⟨xk, hxk_mem, hxk_eq⟩ := hcoord (row k)
    let e : I →₀ ℤ := Finsupp.single (row k) 1
    let g' := s.state.exchange.degreeMutation k g
    have hg_col : g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)) = 0 := by
      rw [← hg]
      exact congrArg g (Finsupp.ext fun m ↦ (s.state.dividedColumnVector_apply k m).symm)
    have hl_lift (l : ℕ) : ∃ z : A, (l ≤ (s.state.polynomial k).degree →
        z ∈ 𝒜 (g e + g' e) ∧
          ι z = (s.chart.monomial (e + s.state.exchangeExponent k l) : B)) := by
      by_cases hl : l ≤ (s.state.polynomial k).degree
      · obtain ⟨z, hz, hze⟩ := exists_mem_grade_of_nonneg s ι g hcoord fun m ↦ by
          simpa only [add_comm e] using s.state.exchangeExponent_add_single_nonneg k l m
        rw [add_comm (s.state.exchangeExponent k l) e] at hz hze
        have hdeg : g (e + s.state.exchangeExponent k l) = g e + g' e := by
          rw [map_add, s.apply_exchangeExponent_eq_degreeMutation g k hg_col hl]
        exact ⟨z, fun _ ↦ ⟨hdeg ▸ hz, hze⟩⟩
      · exact ⟨0, fun h' ↦ (hl h').elim⟩
    let zsum : A := ∑ l ∈ Finset.range ((s.state.polynomial k).degree + 1),
      (c.toScalar ((s.state.polynomial k).coeff l) *
        ((u ^ s.form e (s.state.exchangeExponent k l) : Rˣ) : R)) • (hl_lift l).choose
    have hz_mem : zsum ∈ 𝒜 (g e + g' e) := Submodule.sum_mem _ fun l hl ↦
      Submodule.smul_mem _ _
        ((hl_lift l).choose_spec (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).1
    have hιz : ι zsum = ι (xk * y) := by
      rw [map_mul, hxk_eq, hy, h.coordinate_eq, s.exchangeElement_def, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hz_eq := ((hl_lift l).choose_spec (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).2
      rw [map_smul, hz_eq, Algebra.mul_smul_comm, s.chart.val_monomial_mul, smul_smul]
    refine ⟨y, ?_, hy⟩
    have hxy : xk * y = zsum := hι hιz.symm
    exact TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft 𝒜 hxk_mem
      (s.mem_nonZeroDivisorsLeft_of_injective_eq_unit ι hι hxk_eq) (hxy ▸ hz_mem)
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
    have h_ex : b.state.exchange = a.state.exchange.mutation k := by
      rw [hab.state_eq, ExchangeData.mutation_exchange]
    rw [ExchangeMatrix.degreeMutationWord_cons, ← h_ex]
    refine ih (hg.mutation hab) (fun x hx ↦ hvar ?_) ?_
    · exact (hab.step.reachable.clusterVariables_eq ▸ hx)
    · exact hab.exists_mem_grade_coordinate ι hι (hg.apply k) hcoord
        (hvar (mutable_coordinate_mem_clusterVariables hab.step.reachable k))

/-- If the frozen coordinate `j` lifts to a homogeneous element of `𝒜` and its inverse lies in
`ι.range`, then its inverse lifts to a homogeneous element of opposite degree. -/
theorem exists_mem_grade_inv_frozen (s : Seed c row u B) {𝒜 : H → Submodule R A}
    [GradedAlgebra 𝒜] (ι : A →ₐ[R] B) (hι : Function.Injective ι)
    (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hcoord : ∀ i : I, ∃ x ∈ 𝒜 (g (Finsupp.single i 1)),
      ι x = (s.chart.monomial (Finsupp.single i 1) : B))
    {j : {i : I // i ∉ Set.range row}}
    (hj : (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ ι.range) :
    ∃ x ∈ 𝒜 (g (-Finsupp.single j.val 1)),
      ι x = (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) := by
  obtain ⟨y, hy⟩ := hj
  change ι y = (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) at hy
  obtain ⟨xj, hxj_mem, hxj_eq⟩ := hcoord j.val
  have hmul : xj * y = 1 := hι <| by
    rw [map_mul, hxj_eq, hy, Units.mul_inv, map_one]
  have hone : xj * y ∈ 𝒜 (g (Finsupp.single j.val 1) + g (-Finsupp.single j.val 1)) := by
    rw [← map_add, add_neg_cancel, map_zero, hmul]
    exact SetLike.one_mem_graded 𝒜
  exact ⟨y, TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft 𝒜 hxj_mem
    (s.mem_nonZeroDivisorsLeft_of_injective_eq_unit ι hι hxj_eq) hone, hy⟩

end Lifts

section GradedHom

variable {𝕂 R I K A B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [AddCommGroup H] [DecidableEq H] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

private noncomputable def clusterGen (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    ((Σ _p : {p : List K × Seed c row u B // s.IsMutationWord p.1 p.2}, K) ⊕
      {i : I // i ∉ Set.range row} ⊕ S) → s.clusterAlgebra S :=
  Sum.elim
    (fun ⟨⟨⟨_, t⟩, hw⟩, k⟩ ↦ ⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
      mutable_coordinate_mem_clusterAlgebra hw.reachable S k⟩)
    (Sum.elim
      (fun j ↦ ⟨(s.chart.monomial (Finsupp.single j.val 1) : B),
        s.frozen_coordinate_mem_clusterAlgebra S j⟩)
      (fun j ↦ ⟨(((s.chart.monomial (Finsupp.single j.val.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S j.property⟩))

private theorem adjoin_clusterGen_eq_top (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    Algebra.adjoin R (Set.range (s.clusterGen S)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmap : s.clusterAlgebra S ≤
      (Algebra.adjoin R (Set.range (s.clusterGen S))).map (s.clusterAlgebra S).val := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
      exact ⟨s.clusterGen S (Sum.inl ⟨⟨⟨w, t⟩, hw⟩, k⟩),
        Algebra.subset_adjoin (Set.mem_range_self _), rfl⟩
    · exact ⟨s.clusterGen S (Sum.inr (Sum.inl j)),
        Algebra.subset_adjoin (Set.mem_range_self _), rfl⟩
    · exact ⟨s.clusterGen S (Sum.inr (Sum.inr ⟨j, hj⟩)),
        Algebra.subset_adjoin (Set.mem_range_self _), rfl⟩
  obtain ⟨y, hy, hyx⟩ := hmap x.property
  exact Subtype.ext hyx ▸ hy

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
    {d : H} {x : s.clusterAlgebra S} (hx : x ∈ s.clusterAlgebraGrading g S d) :
    s.realizeClusterAlgebra S ι hι hvar (fun j ↦ let ⟨a, _, ha⟩ := hcoord j.val; ⟨a, ha⟩)
      hinv x ∈ 𝒜 d := by
  have := clusterAlgebraGradedAlgebraOfSubset hg hU S
  let deg : ((Σ _p : {p : List K × Seed c row u B // s.IsMutationWord p.1 p.2}, K) ⊕
      {i : I // i ∉ Set.range row} ⊕ S) → H := Sum.elim
    (fun ⟨⟨⟨w, _⟩, _⟩, k⟩ ↦ s.state.exchange.degreeMutationWord g w (Finsupp.single (row k) 1))
    (Sum.elim (fun j ↦ g (Finsupp.single j.val 1)) (fun j ↦ g (-Finsupp.single j.val.val 1)))
  let φ := s.realizeClusterAlgebra S ι hι hvar
    (fun j ↦ let ⟨a, _, ha⟩ := hcoord j.val; ⟨a, ha⟩) hinv
  refine φ.map_mem_of_adjoin_range_eq_top (e := s.clusterGen S) (deg := deg)
    (s.adjoin_clusterGen_eq_top S) ?_ ?_ hx
  · rintro (⟨⟨⟨w, t⟩, hw⟩, k⟩ | j | j) <;> dsimp only [clusterGen, deg, Sum.elim_inl, Sum.elim_inr]
    · rw [mem_clusterAlgebraGrading_iff, hw.mem_grade_iff_of_mem_upperClusterAlgebra hg
        (hU (mutable_coordinate_mem_clusterVariables hw.reachable k))]
      exact t.chart.monomial_mem_grade _ _
    · rw [mem_clusterAlgebraGrading_iff]
      exact s.chart.monomial_mem_grade g.toAddMonoidHom _
    · rw [mem_clusterAlgebraGrading_iff]
      change (((s.chart.monomial (Finsupp.single j.val.val 1))⁻¹ : Bˣ) : B) ∈
        s.chart.grade g.toAddMonoidHom (g (-Finsupp.single j.val.val 1))
      rw [s.chart.monomial_inv s.isAlt]
      exact s.chart.monomial_mem_grade g.toAddMonoidHom _
  · rintro (⟨⟨⟨w, t⟩, hw⟩, k⟩ | j | j)
    · obtain ⟨a, ha, hae⟩ := hw.exists_mem_grade_coordinate ι hι hg hvar hcoord (row k)
      have heq : φ (s.clusterGen S (Sum.inl ⟨⟨⟨w, t⟩, hw⟩, k⟩)) = a := hι (by
        simpa only [φ, clusterGen, Sum.elim_inl, apply_realizeClusterAlgebra] using hae.symm)
      exact heq ▸ ha
    · obtain ⟨a, ha, hae⟩ := hcoord j.val
      have heq : φ (s.clusterGen S (Sum.inr (Sum.inl j))) = a := hι (by
        simpa only [φ, clusterGen, Sum.elim_inl, Sum.elim_inr,
          apply_realizeClusterAlgebra] using hae.symm)
      exact heq ▸ ha
    · obtain ⟨a, ha, hae⟩ := exists_mem_grade_inv_frozen s ι hι g hcoord (hinv j.val j.property)
      have heq : φ (s.clusterGen S (Sum.inr (Sum.inr j))) = a := hι (by
        simpa only [φ, clusterGen, Sum.elim_inr, apply_realizeClusterAlgebra] using hae.symm)
      exact heq ▸ ha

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
    s.clusterAlgebraGrading g S →ₐᵍ[R] 𝒜 :=
  letI := clusterAlgebraGradedAlgebraOfSubset hg hU S
  { toAlgHom := s.realizeClusterAlgebra S ι hι hvar
      (fun j ↦ let ⟨a, _, ha⟩ := hcoord j.val; ⟨a, ha⟩) hinv
    map_mem := s.realizeClusterAlgebra_mem_grade_of_subset S ι hι hg hU hvar hcoord hinv }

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
      s.realizeClusterAlgebra S ι hι hvar (fun j ↦ let ⟨a, _, ha⟩ := hcoord j.val; ⟨a, ha⟩)
        hinv :=
  (rfl)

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
    {d : H} {x : s.clusterAlgebra S} (hx : x ∈ s.clusterAlgebraGrading g S d) :
    s.realizeClusterAlgebra S ι hι hvar (fun j ↦ let ⟨a, _, ha⟩ := hcoord j.val; ⟨a, ha⟩)
      hinv x ∈ 𝒜 d :=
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
    letI := clusterAlgebraGradedAlgebra hg S
    s.clusterAlgebraGrading g S →ₐᵍ[R] 𝒜 :=
  letI := clusterAlgebraGradedAlgebra hg S
  { toAlgHom := s.realizeClusterAlgebra S ι hι hvar
      (fun j ↦ let ⟨a, _, ha⟩ := hcoord j.val; ⟨a, ha⟩) hinv
    map_mem := s.realizeClusterAlgebra_mem_grade S ι hι hg hvar hcoord hinv }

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
    letI := clusterAlgebraGradedAlgebra hg S
    (s.realizeClusterAlgebraGraded S ι hι hg hvar hcoord hinv).toAlgHom =
      s.realizeClusterAlgebra S ι hι hvar (fun j ↦ let ⟨a, _, ha⟩ := hcoord j.val; ⟨a, ha⟩)
        hinv :=
  (rfl)

end DivisionRing

section Checks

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

end Checks

end TauCeti.Seed
