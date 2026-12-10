/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Grading
public import TauCeti.Algebra.Cluster.Seed.Homogeneous

/-!
# Homogeneous polynomial exchanges

If a degree map vanishes on the divided exchange columns, every summand of a polynomial
exchange has the degree assigned to the new coordinate by matrix mutation. Therefore the
new coordinate is homogeneous in the old chart, with respect to the grading of the based
torus by the exponent degree map. Scalars have degree zero.

This calculation applies to classical and quantum charts and uses the same degree transport
as the principal g-vector recurrence. In the binomial case it is the one-step homogeneity
calculation of Fomin and Zelevinsky, *Cluster algebras IV: Coefficients*, §6.
-/

public section

namespace TauCeti.Seed

open Finset

variable {𝕂 R I K B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Semiring B]
  [Algebra R B] [Fintype I] [DecidableEq I] [AddCommGroup H]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- All exchange exponents have the degree of the new mutable coordinate when the
degree map annihilates the divided exchange column. -/
theorem apply_exchangeExponent_eq_degreeMutation (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (k : K)
    (hg : g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)) = 0)
    {l : ℕ} (hl : l ≤ (s.state.polynomial k).degree) :
    g (s.state.exchangeExponent k l) =
      s.state.exchange.degreeMutation k g (Finsupp.single (row k) 1) := by
  rw [s.state.exchangeExponent_eq_matrixMutationLeft_col_add k hl, map_add, map_smul,
    hg, smul_zero, add_zero, s.state.exchange.degreeMutation_single]

/-- The exchange element lies in the image of the homogeneous component of the old
torus having the new coordinate's degree. -/
theorem exchangeElement_mem_map_gradeByAddHom (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (k : K)
    (hg : g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)) = 0) :
    s.exchangeElement k ∈
      (TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutation k g (Finsupp.single (row k) 1))).map
          s.chart.eval.toLinearMap := by
  rw [s.exchangeElement_eq_eval]
  refine Submodule.mem_map_of_mem ?_
  apply Submodule.sum_mem
  intro l hl
  have hd := s.apply_exchangeExponent_eq_degreeMutation g k hg
    (Nat.lt_succ_iff.mp (mem_range.mp hl))
  rw [← hd, QuantumTorus.monomial_def, TwistedMonoidAlgebra.gradeByAddHom_eq]
  exact TwistedMonoidAlgebra.smul_of_mem_gradeBy _ _ _

variable [DecidableEq K] {s t : Seed c row u B} {k : K}

/-- The transported degree map kills all divided columns in the mutated seed. -/
theorem IsMutation.degreeMutation_dividedColumn_eq_zero (h : s.IsMutation k t)
    (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : ∀ j, g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn j)) = 0)
    (j : K) :
    s.state.exchange.degreeMutation k g (Finsupp.equivFunOnFinite.symm (t.state.dividedColumn j)) =
      0 := by
  have hd (j : K) : s.state.dividedColumn j =
      fun i ↦ s.state.exchange.matrix i j / (s.state.polynomial j).degree :=
    funext (s.state.dividedColumn_def j)
  simp_rw [hd] at hg
  have ht : (s.state.mutation c k).dividedColumn j = fun i ↦
      (s.state.exchange.mutation k).matrix i j / (s.state.polynomial j).degree := by
    funext i
    rw [ExchangeData.dividedColumn_def, ExchangeData.mutation_exchange,
      ExchangeData.mutation_polynomial, ExchangeData.degree_mutatedPolynomial]
  rw [h.state_eq, ht]
  exact s.state.exchange.degreeMutation_dividedColumn_eq_zero k g
    (fun j ↦ (s.state.polynomial j).degree) s.state.degree_pos_int s.state.degree_dvd hg j

/-- Every coordinate of an adjacent seed is homogeneous in the old chart, with
its degree given by transport through the mutation. -/
theorem IsMutation.coordinate_mem_map_gradeByAddHom (h : s.IsMutation k t)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (i : I)
    (hg : g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)) = 0) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈
      (TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutation k g (Finsupp.single i 1))).map
          s.chart.eval.toLinearMap := by
  by_cases hi : i = row k
  · subst i
    rw [h.coordinate_eq]
    exact s.exchangeElement_mem_map_gradeByAddHom g k hg
  rw [h.coordinate_eq_of_ne i hi, ExchangeMatrix.degreeMutation_single_of_ne _ _ _ hi,
    ← s.chart.eval_monomial]
  refine Submodule.mem_map_of_mem ?_
  rw [QuantumTorus.monomial_def, TwistedMonoidAlgebra.gradeByAddHom_eq]
  exact TwistedMonoidAlgebra.of_mem_gradeBy _ _

section IsGrading

variable {H : Type*} [AddCommGroup H]

omit [DecidableEq K] in
/-- A linear degree map `g` on the exponent lattice is a grading of `s` when it annihilates
every divided exchange column `β_k = b_{•k} / r_k`. -/
def IsGrading (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H) : Prop :=
  ∀ k, g (s.state.dividedColumnVector k) = 0

omit [DecidableEq K] in
/-- A degree map is a grading of `s` iff it kills every divided exchange column. -/
theorem isGrading_iff (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    s.IsGrading g ↔ ∀ k, g (s.state.dividedColumnVector k) = 0 :=
  (Iff.rfl)

omit [DecidableEq K] in
/-- A grading kills each divided exchange column. -/
theorem IsGrading.apply {s : Seed c row u B} {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g)
    (k : K) : g (s.state.dividedColumnVector k) = 0 :=
  hg k

omit [DecidableEq K] in
/-- A grading annihilates every exchange column of `s`. -/
theorem IsGrading.column_eq_zero {s : Seed c row u B} {g : (I →₀ ℤ) →ₗ[ℤ] H}
    (hg : s.IsGrading g) (k : K) :
    g (Finsupp.equivFunOnFinite.symm (s.state.exchange.matrix.col k)) = 0 := by
  rw [s.state.column_eq_degree_smul_dividedColumnVector, map_smul, hg k, smul_zero]

omit [DecidableEq K] in
/-- For binary exchange data, a linear map is a grading iff it kills the exchange columns. -/
theorem isGrading_iff_of_isBinary {s : Seed c row u B} (hb : s.state.IsBinary)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    s.IsGrading g ↔ ∀ k, g (Finsupp.equivFunOnFinite.symm (s.state.exchange.matrix.col k)) = 0 := by
  refine ⟨fun hg ↦ hg.column_eq_zero, fun hg k ↦ ?_⟩
  simpa only [s.state.column_eq_degree_smul_dividedColumnVector, hb.apply k,
    ExchangePolynomial.degree_binary, Nat.cast_one, one_smul]
    using hg k

omit [DecidableEq K] in
/-- A degree map into a torsion-free group is a grading iff it kills the exchange columns. -/
theorem isGrading_iff_of_isAddTorsionFree [IsAddTorsionFree H] (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    s.IsGrading g ↔ ∀ k, g (Finsupp.equivFunOnFinite.symm (s.state.exchange.matrix.col k)) = 0 := by
  refine ⟨fun hg ↦ hg.column_eq_zero, fun hg k ↦ ?_⟩
  have hk := hg k
  rwa [s.state.column_eq_degree_smul_dividedColumnVector, map_smul,
    IsAddTorsionFree.zsmul_eq_zero_iff_right (s.state.degree_ne_zero_int k)] at hk

/-- Mutating a seed transports every grading along `degreeMutation`. -/
theorem IsGrading.mutation {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) :
    t.IsGrading (s.state.exchange.degreeMutation k g) := by
  intro j
  simpa only [ExchangeData.dividedColumnVector_def] using
    h.degreeMutation_dividedColumn_eq_zero g (fun m ↦ by
      simpa only [ExchangeData.dividedColumnVector_def] using hg m) j

omit [DecidableEq K] in
/-- The exchange element lies in the homogeneous piece of `s.chart.grade` having the new
coordinate's degree. -/
theorem exchangeElement_mem_grade_degreeMutation (s : Seed c row u B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (k : K) (hg : g (s.state.dividedColumnVector k) = 0) :
    s.exchangeElement k ∈
      s.chart.grade g.toAddMonoidHom
        (s.state.exchange.degreeMutation k g (Finsupp.single (row k) 1)) := by
  rw [s.chart.grade_eq_map]
  exact s.exchangeElement_mem_map_gradeByAddHom g k
    (by simpa only [ExchangeData.dividedColumnVector_def] using hg)

/-- Every coordinate of an adjacent seed is homogeneous in `s.chart.grade`, with degree given
by `degreeMutation`. -/
theorem IsMutation.coordinate_mem_grade {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (g : (I →₀ ℤ) →ₗ[ℤ] H) (i : I)
    (hg : g (s.state.dividedColumnVector k) = 0) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈
      s.chart.grade g.toAddMonoidHom
        (s.state.exchange.degreeMutation k g (Finsupp.single i 1)) := by
  rw [s.chart.grade_eq_map]
  exact h.coordinate_mem_map_gradeByAddHom g i
    (by simpa only [ExchangeData.dividedColumnVector_def] using hg)

end IsGrading

section Overlap

variable {H : Type*} [AddCommGroup H]

/-- An adjacent monomial whose exponent at the mutated direction is nonnegative is homogeneous in
the initial chart, with degree transported by `degreeMutation`. -/
theorem IsMutation.monomial_mem_grade_of_nonneg {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (s.state.dividedColumnVector k) = 0) {a : I →₀ ℤ} (ha : 0 ≤ a (row k)) :
    (t.chart.monomial a : B) ∈
      s.chart.grade g.toAddMonoidHom (s.state.exchange.degreeMutation k g a) := by
  exact h.monomial_mem_grade_of_compatible (d := g.toAddMonoidHom)
    (d' := (s.state.exchange.degreeMutation k g).toAddMonoidHom)
    (fun b hb ↦ ExchangeMatrix.degreeMutation_apply_of_apply_eq_zero _ _ _ hb)
    (h.coordinate_mem_grade g (row k) hg) ha

private theorem IsMutation.eval_mem_grade_of_support_nonneg {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (s.state.dividedColumnVector k) = 0)
    (p : QuantumTorus R (I →₀ ℤ) u t.form) (d : H)
    (hp : ∀ a ∈ ((QuantumTorus.basis u t.form).repr p).support,
      s.state.exchange.degreeMutation k g a = d ∧ 0 ≤ a (row k)) :
    t.chart.eval p ∈ s.chart.grade g.toAddMonoidHom d := by
  rw [← (QuantumTorus.basis u t.form).repr.symm_apply_apply p, t.chart.eval_repr_symm]
  refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hdeg, hnonneg⟩ := hp a ha
  exact hdeg ▸ h.monomial_mem_grade_of_nonneg g hg hnonneg

private theorem IsMutation.mul_decompose_mem_grade [DecidableEq H] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (s.state.dividedColumnVector k) = 0) {x : B} (htx : x ∈ t.chart.eval.range)
    (n : ℕ) (hn : ∀ b ∈ ((QuantumTorus.basis u t.form).repr
      (t.chart.laurentExpansion ⟨x, htx⟩)).support, (-b (row k)).toNat ≤ n) (a : H) :
    ((t.chart.monomial (Finsupp.single (row k) 1) ^ n : Bˣ) : B) *
        (DirectSum.decompose (t.chart.eval.range.grading
          (t.chart.grade (s.state.exchange.degreeMutation k g).toAddMonoidHom)) ⟨x, htx⟩ a :
          t.chart.eval.range) ∈
      s.chart.grade g.toAddMonoidHom
        (n • s.state.exchange.degreeMutation k g (Finsupp.single (row k) 1) + a) := by
  let g' := s.state.exchange.degreeMutation k g
  let e : I →₀ ℤ := Finsupp.single (row k) 1
  let q := t.chart.laurentExpansion
    (DirectSum.decompose (t.chart.eval.range.grading (t.chart.grade g'.toAddMonoidHom))
      ⟨x, htx⟩ a : t.chart.eval.range)
  have heq : ((t.chart.monomial e ^ n : Bˣ) : B) *
      (DirectSum.decompose (t.chart.eval.range.grading (t.chart.grade g'.toAddMonoidHom))
        ⟨x, htx⟩ a : t.chart.eval.range) =
      t.chart.eval (QuantumTorus.monomial u t.form (n • e) * q) := by
    rw [map_mul, t.chart.eval_monomial, t.chart.eval_laurentExpansion,
      ← t.chart.val_monomial_pow t.isAlt, Units.val_pow_eq_pow_val]
  rw [heq]
  refine h.eval_mem_grade_of_support_nonneg g hg _ _ fun b hb ↦ ?_
  rw [Finsupp.mem_support_iff, QuantumTorus.basis_repr_monomial_mul_apply_sub] at hb
  have hqb : (QuantumTorus.basis u t.form).repr q (b - n • e) ≠ 0 := left_ne_zero_of_mul hb
  rw [BasedChart.basis_repr_laurentExpansion_decompose_rangeGrading] at hqb
  split_ifs at hqb with hdeg
  · have hsup : b - n • e ∈ ((QuantumTorus.basis u t.form).repr
        (t.chart.laurentExpansion ⟨x, htx⟩)).support := Finsupp.mem_support_iff.mpr hqb
    have hle : (-(b - n • e) (row k)).toNat ≤ n :=
      hn _ hsup
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, e, Finsupp.single_eq_same,
      nsmul_eq_mul, mul_one] at hle
    refine ⟨?_, by omega⟩
    have hgb : b = n • e + (b - n • e) := by abel
    rw [hgb, map_add, map_nsmul]
    exact congrArg (n • g' e + ·) hdeg
  · exact (hqb rfl).elim

omit [Fintype I] [DecidableEq I] in
private theorem sum_coe_decompose_rangeGrading [DecidableEq H]
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    [(i : H) → (y : M.eval.range.grading (M.grade g.toAddMonoidHom) i) → Decidable (y ≠ 0)]
    {x : B} (hx : x ∈ M.eval.range) {U : Finset H}
    (hU : (DirectSum.decompose (M.eval.range.grading (M.grade g.toAddMonoidHom))
      ⟨x, hx⟩).support ⊆ U) :
    ∑ a ∈ U, ((DirectSum.decompose (M.eval.range.grading (M.grade g.toAddMonoidHom)) ⟨x, hx⟩ a :
      M.eval.range) : B) = x := by
  have hsub : ∑ a ∈ (DirectSum.decompose (M.eval.range.grading (M.grade g.toAddMonoidHom))
      ⟨x, hx⟩).support,
      ((DirectSum.decompose (M.eval.range.grading (M.grade g.toAddMonoidHom)) ⟨x, hx⟩ a :
        M.eval.range) : B) = x := by
    simpa using congrArg Subtype.val
      (DirectSum.sum_support_decompose (M.eval.range.grading (M.grade g.toAddMonoidHom)) ⟨x, hx⟩)
  exact (Finset.sum_subset hU fun a _ ha ↦ by
    rw [DFinsupp.notMem_support_iff.mp ha]
    rfl).symm.trans hsub

/-- On the intersection of two adjacent chart ranges, the homogeneous components of a cluster
grading coincide with those of its mutation. -/
theorem IsMutation.coe_decompose_eq [DecidableEq H] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (s.state.dividedColumnVector k) = 0)
    {x : B} (hsx : x ∈ s.chart.eval.range) (htx : x ∈ t.chart.eval.range) (d : H) :
    ((DirectSum.decompose (s.chart.eval.range.grading (s.chart.grade g.toAddMonoidHom)) ⟨x, hsx⟩ d :
        s.chart.eval.range) : B) =
      ((DirectSum.decompose
          (t.chart.eval.range.grading
            (t.chart.grade (s.state.exchange.degreeMutation k g).toAddMonoidHom))
          ⟨x, htx⟩ d : t.chart.eval.range) : B) := by
  classical
  let g' := s.state.exchange.degreeMutation k g
  let ds := DirectSum.decompose (s.chart.eval.range.grading (s.chart.grade g.toAddMonoidHom))
    ⟨x, hsx⟩
  let dt := DirectSum.decompose (t.chart.eval.range.grading (t.chart.grade g'.toAddMonoidHom))
    ⟨x, htx⟩
  let f_s := fun a ↦ ((ds a : s.chart.eval.range) : B)
  let f_t := fun a ↦ ((dt a : t.chart.eval.range) : B)
  let U := ds.support ∪ dt.support
  by_cases hd : d ∈ U
  · let e : I →₀ ℤ := Finsupp.single (row k) 1
    let p := t.chart.laurentExpansion ⟨x, htx⟩
    let n := ((QuantumTorus.basis u t.form).repr p).support.sup fun b ↦ (-b (row k)).toNat
    let y : Bˣ := t.chart.monomial e ^ n
    have hy : (y : B) ∈ s.chart.grade g.toAddMonoidHom (n • g' e) := by
      simpa only [y, Units.val_pow_eq_pow_val] using
        s.chart.pow_mem_grade g.toAddMonoidHom (h.coordinate_mem_grade g (row k) hg) n
    let shift : H ↪ H := ⟨fun a ↦ n • g' e + a, add_right_injective _⟩
    have hsum_eq : ∑ b ∈ U.map shift, (y : B) * f_s (b - n • g' e) =
        ∑ b ∈ U.map shift, (y : B) * f_t (b - n • g' e) := by
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, shift, add_sub_cancel_left,
        ← Finset.mul_sum]
      rw [sum_coe_decompose_rangeGrading s.chart g hsx Finset.subset_union_left,
        sum_coe_decompose_rangeGrading t.chart g' htx Finset.subset_union_right]
    have hcoeff := s.chart.eq_of_sum_grade_eq g.toAddMonoidHom
      (f := fun b ↦ (y : B) * f_s (b - n • g' e))
      (f' := fun b ↦ (y : B) * f_t (b - n • g' e))
      (fun b _ ↦ by
        have hfs : f_s (b - n • g' e) ∈ s.chart.grade g.toAddMonoidHom (b - n • g' e) :=
          (Subalgebra.mem_grading_iff _ _).mp
            (ds _).property
        simpa only [add_sub_cancel] using s.chart.mul_mem_grade g.toAddMonoidHom hy hfs)
      (fun b _ ↦ by
        have hm : _ ∈ s.chart.grade g.toAddMonoidHom (n • g' e + (b - n • g' e)) :=
          h.mul_decompose_mem_grade g hg htx n
            (fun _ hb ↦ Finset.le_sup (f := fun a ↦ (-a (row k)).toNat) hb) (b - n • g' e)
        rwa [add_sub_cancel] at hm)
      hsum_eq (Finset.mem_map.mpr ⟨d, hd, rfl⟩)
    simp only [Function.Embedding.coeFn_mk, shift, add_sub_cancel_left] at hcoeff
    exact y.mul_right_inj.mp hcoeff
  · have hds := DFinsupp.notMem_support_iff.mp fun hmem ↦ hd (Finset.mem_union_left _ hmem)
    have hdt := DFinsupp.notMem_support_iff.mp fun hmem ↦ hd (Finset.mem_union_right _ hmem)
    dsimp only [ds] at hds
    dsimp only [dt, g'] at hdt
    simp [hds, hdt]

/-- An element lying in both adjacent chart ranges is homogeneous in one chart iff it is
homogeneous of the transported degree in the other. -/
theorem IsMutation.mem_grade_iff {s t : Seed c row u B} {k : K} (h : s.IsMutation k t)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (hg : g (s.state.dividedColumnVector k) = 0)
    {x : B} (hsx : x ∈ s.chart.eval.range) (htx : x ∈ t.chart.eval.range) (d : H) :
    x ∈ s.chart.grade g.toAddMonoidHom d ↔
      x ∈ t.chart.grade (s.state.exchange.degreeMutation k g).toAddMonoidHom d := by
  classical
  rw [s.chart.mem_grade_iff_coe_decompose_eq _ ⟨x, hsx⟩ d,
    t.chart.mem_grade_iff_coe_decompose_eq _ ⟨x, htx⟩ d, h.coe_decompose_eq g hg hsx htx d]

/-- An element of `s.chart.eval.range` that is homogeneous in an adjacent chart is homogeneous
of the corresponding degree in `s`. -/
theorem IsMutation.mem_grade_of_mem_range {s t : Seed c row u B} {k : K} (h : s.IsMutation k t)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (hg : g (s.state.dividedColumnVector k) = 0)
    {x : B} (hsx : x ∈ s.chart.eval.range) {d : H}
    (hx : x ∈ t.chart.grade (s.state.exchange.degreeMutation k g).toAddMonoidHom d) :
    x ∈ s.chart.grade g.toAddMonoidHom d :=
  (h.mem_grade_iff g hg hsx (t.chart.grade_le_range _ d hx) d).mpr hx

/-- An element of `t.chart.eval.range` that is homogeneous in `s` is homogeneous of the
transported degree in the adjacent chart `t`. -/
theorem IsMutation.mem_grade_of_mem_range_target {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (s.state.dividedColumnVector k) = 0)
    {x : B} (htx : x ∈ t.chart.eval.range) {d : H}
    (hx : x ∈ s.chart.grade g.toAddMonoidHom d) :
    x ∈ t.chart.grade (s.state.exchange.degreeMutation k g).toAddMonoidHom d :=
  (h.mem_grade_iff g hg (s.chart.grade_le_range _ d hx) htx d).mp hx

end Overlap

end TauCeti.Seed
