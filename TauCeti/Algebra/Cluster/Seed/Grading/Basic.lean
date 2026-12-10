/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Grading
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Grading
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Grading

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
  have hcol : Finsupp.equivFunOnFinite.symm (s.state.exchange.matrix.col k) =
      ((s.state.polynomial k).degree : ℤ) • s.state.dividedColumnVector k := by
    ext i
    simp [s.state.mul_dividedColumn]
  rw [hcol, map_smul, hg k, smul_zero]

omit [DecidableEq K] in
/-- For binary exchange data, a linear map is a grading iff it kills the exchange columns. -/
theorem isGrading_iff_of_isBinary {s : Seed c row u B} (hb : s.state.IsBinary)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    s.IsGrading g ↔ ∀ k, g (Finsupp.equivFunOnFinite.symm (s.state.exchange.matrix.col k)) = 0 := by
  refine ⟨fun hg ↦ hg.column_eq_zero, fun hg k ↦ ?_⟩
  have hdeg : ((s.state.polynomial k).degree : ℤ) = 1 := by simp [hb.apply k]
  have hcol : s.state.dividedColumnVector k =
      Finsupp.equivFunOnFinite.symm (s.state.exchange.matrix.col k) := by
    ext i
    have hmul := s.state.mul_dividedColumn k i
    rw [hdeg, one_mul] at hmul
    simp [hmul]
  rw [hcol, hg k]

omit [DecidableEq K] in
private theorem dividedColumnVector_eq_symm (s : Seed c row u B) (k : K) :
    s.state.dividedColumnVector k = Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k) := by
  ext i
  simp [ExchangeData.dividedColumnVector_apply]

/-- Mutating a seed transports every grading along `degreeMutation`. -/
theorem IsGrading.mutation {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) {g : (I →₀ ℤ) →ₗ[ℤ] H} (hg : s.IsGrading g) :
    t.IsGrading (s.state.exchange.degreeMutation k g) := by
  intro j
  rw [t.dividedColumnVector_eq_symm j]
  exact h.degreeMutation_dividedColumn_eq_zero g
    (fun m ↦ (s.dividedColumnVector_eq_symm m) ▸ hg m) j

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
    ((s.dividedColumnVector_eq_symm k) ▸ hg)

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
    ((s.dividedColumnVector_eq_symm k) ▸ hg)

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
  let e : I →₀ ℤ := Finsupp.single (row k) 1
  let g' := s.state.exchange.degreeMutation k g
  let a₀ := a - a (row k) • e
  have hoff : a₀ (row k) = 0 := by simp [a₀, e]
  have hsplit : a (row k) • e + a₀ = a := by dsimp only [a₀]; abel
  have hm : (t.chart.monomial a₀ : B) ∈ s.chart.grade g.toAddMonoidHom (g' a₀) := by
    rw [h.monomial_eq_of_apply_eq_zero hoff,
      ExchangeMatrix.degreeMutation_apply_of_apply_eq_zero _ _ _ hoff]
    exact s.chart.monomial_mem_grade g.toAddMonoidHom a₀
  have hn : (t.chart.monomial (a (row k) • e) : B) ∈
      s.chart.grade g.toAddMonoidHom (g' (a (row k) • e)) := by
    have hpow := s.chart.pow_mem_grade g.toAddMonoidHom (h.coordinate_mem_grade g (row k) hg)
      (a (row k)).toNat
    rw [t.chart.val_monomial_pow t.isAlt, ← Nat.cast_smul_eq_nsmul ℤ _ e,
      ← Nat.cast_smul_eq_nsmul ℤ _ (g' e), Int.toNat_of_nonneg ha] at hpow
    simpa only [LinearMap.toAddMonoidHom_coe, map_zsmul] using hpow
  have hp := s.chart.mul_mem_grade g.toAddMonoidHom hn hm
  rw [t.chart.val_monomial_mul, hsplit, ← map_add, hsplit] at hp
  exact (Submodule.smul_mem_iff_of_isUnit (s.chart.grade g.toAddMonoidHom (g' a))
    (u ^ t.form (a (row k) • e) a₀).isUnit).mp hp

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
    (a : H) :
    let g' := s.state.exchange.degreeMutation k g
    let e : I →₀ ℤ := Finsupp.single (row k) 1
    let p := t.chart.laurentExpansion ⟨x, htx⟩
    let n := ((QuantumTorus.basis u t.form).repr p).support.sup fun b ↦ (-b (row k)).toNat
    let y : Bˣ := t.chart.monomial e ^ n
    (y : B) * (DirectSum.decompose (t.chart.rangeGrading g'.toAddMonoidHom) ⟨x, htx⟩ a :
        t.chart.eval.range) ∈
      s.chart.grade g.toAddMonoidHom (n • g' e + a) := by
  intro g' e p n y
  let q := t.chart.laurentExpansion
    (DirectSum.decompose (t.chart.rangeGrading g'.toAddMonoidHom) ⟨x, htx⟩ a : t.chart.eval.range)
  have heq : (y : B) * (DirectSum.decompose (t.chart.rangeGrading g'.toAddMonoidHom)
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
  · have hsup : b - n • e ∈ ((QuantumTorus.basis u t.form).repr p).support :=
      Finsupp.mem_support_iff.mpr hqb
    have hle : (-(b - n • e) (row k)).toNat ≤ n :=
      Finset.le_sup (f := fun b ↦ (-b (row k)).toNat) hsup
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
    [(i : H) → (y : M.rangeGrading g.toAddMonoidHom i) → Decidable (y ≠ 0)]
    {x : B} (hx : x ∈ M.eval.range) {U : Finset H}
    (hU : (DirectSum.decompose (M.rangeGrading g.toAddMonoidHom) ⟨x, hx⟩).support ⊆ U) :
    ∑ a ∈ U, ((DirectSum.decompose (M.rangeGrading g.toAddMonoidHom) ⟨x, hx⟩ a :
      M.eval.range) : B) = x := by
  have hsub : ∑ a ∈ (DirectSum.decompose (M.rangeGrading g.toAddMonoidHom) ⟨x, hx⟩).support,
      ((DirectSum.decompose (M.rangeGrading g.toAddMonoidHom) ⟨x, hx⟩ a :
        M.eval.range) : B) = x := by
    simpa using congrArg Subtype.val
      (DirectSum.sum_support_decompose (M.rangeGrading g.toAddMonoidHom) ⟨x, hx⟩)
  exact (Finset.sum_subset hU fun a _ ha ↦ by
    rw [DFinsupp.notMem_support_iff.mp ha]
    rfl).symm.trans hsub

/-- On the intersection of two adjacent chart ranges, the homogeneous components of a cluster
grading coincide with those of its mutation. -/
theorem IsMutation.coe_decompose_eq [DecidableEq H] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (s.state.dividedColumnVector k) = 0)
    {x : B} (hsx : x ∈ s.chart.eval.range) (htx : x ∈ t.chart.eval.range) (d : H) :
    ((DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom) ⟨x, hsx⟩ d :
        s.chart.eval.range) : B) =
      ((DirectSum.decompose
          (t.chart.rangeGrading (s.state.exchange.degreeMutation k g).toAddMonoidHom)
          ⟨x, htx⟩ d : t.chart.eval.range) : B) := by
  classical
  let g' := s.state.exchange.degreeMutation k g
  let f_s := fun a ↦ ((DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom)
    ⟨x, hsx⟩ a : s.chart.eval.range) : B)
  let f_t := fun a ↦ ((DirectSum.decompose (t.chart.rangeGrading g'.toAddMonoidHom)
    ⟨x, htx⟩ a : t.chart.eval.range) : B)
  let U := (DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom) ⟨x, hsx⟩).support ∪
    (DirectSum.decompose (t.chart.rangeGrading g'.toAddMonoidHom) ⟨x, htx⟩).support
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
          (s.chart.mem_rangeGrading_iff g.toAddMonoidHom).mp
            (DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom) ⟨x, hsx⟩ _).property
        simpa only [add_sub_cancel] using s.chart.mul_mem_grade g.toAddMonoidHom hy hfs)
      (fun b _ ↦ by
        simpa [y, n, p, g', e, f_t] using h.mul_decompose_mem_grade g hg htx (b - n • g' e))
      hsum_eq (Finset.mem_map.mpr ⟨d, hd, rfl⟩)
    simp only [Function.Embedding.coeFn_mk, shift, add_sub_cancel_left] at hcoeff
    exact y.mul_right_inj.mp hcoeff
  · have hds := DFinsupp.notMem_support_iff.mp fun hmem ↦ hd (Finset.mem_union_left _ hmem)
    have hdt := DFinsupp.notMem_support_iff.mp fun hmem ↦ hd (Finset.mem_union_right _ hmem)
    change ((DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom) ⟨x, hsx⟩ d :
        s.chart.eval.range) : B) =
      ((DirectSum.decompose (t.chart.rangeGrading g'.toAddMonoidHom) ⟨x, htx⟩ d :
        t.chart.eval.range) : B)
    simp [hds, hdt]

/-- An element lying in both adjacent chart ranges is homogeneous in one chart iff it is
homogeneous of the transported degree in the other. -/
theorem IsMutation.mem_grade_iff {s t : Seed c row u B} {k : K} (h : s.IsMutation k t)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (hg : g (s.state.dividedColumnVector k) = 0)
    {x : B} (hsx : x ∈ s.chart.eval.range) (htx : x ∈ t.chart.eval.range) (d : H) :
    x ∈ s.chart.grade g.toAddMonoidHom d ↔
      x ∈ t.chart.grade (s.state.exchange.degreeMutation k g).toAddMonoidHom d := by
  classical
  constructor
  · intro hx
    have hdec : ((DirectSum.decompose (s.chart.rangeGrading g.toAddMonoidHom)
        ⟨x, hsx⟩ d : s.chart.eval.range) : B) = x := by
      rw [DirectSum.decompose_of_mem_same (s.chart.rangeGrading g.toAddMonoidHom)
        ((s.chart.mem_rangeGrading_iff g.toAddMonoidHom).mpr hx)]
    rw [← hdec, h.coe_decompose_eq g hg hsx htx d]
    exact (t.chart.mem_rangeGrading_iff _).mp
      (DirectSum.decompose (t.chart.rangeGrading _) ⟨x, htx⟩ d).property
  · intro hx
    have hdec : ((DirectSum.decompose
        (t.chart.rangeGrading (s.state.exchange.degreeMutation k g).toAddMonoidHom)
        ⟨x, htx⟩ d : t.chart.eval.range) : B) = x := by
      rw [DirectSum.decompose_of_mem_same (t.chart.rangeGrading _)
        ((t.chart.mem_rangeGrading_iff _).mpr hx)]
    rw [← hdec, ← h.coe_decompose_eq g hg hsx htx d]
    exact (s.chart.mem_rangeGrading_iff _).mp
      (DirectSum.decompose (s.chart.rangeGrading _) ⟨x, hsx⟩ d).property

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
