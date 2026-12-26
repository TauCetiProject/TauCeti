/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.CoordinateRing.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.Segre

/-!
# Pairs of `2 × 2` matrices with both products a given scalar

Let `R` be a commutative ring and `c ∈ R`. This file proves that the coordinate ring of the scheme
of pairs `(A, B)` of `2 × 2` matrices with `A B = B A = c`
(`Matrix.CyclicCoordinateRing R 2 (Fin 2) c`) is flat over `R`, and reduced if `R` is reduced. There
is no hypothesis on `c`.

## The proof

Let `X = adj B`, so that `B = adj X`. Then `A B = B A = c` holds if and only if the four entries of
`A` and the four entries of `X`, in the same order, are the rows of a `2 × 4` matrix whose `2 × 2`
minors all vanish, and `A₀₀ X₁₁ - A₀₁ X₁₀ = c`. So the coordinate ring is a quotient of the ring of
generic `2 × 4` matrices of rank at most one by one further equation. By the Segre homomorphism
(`MvPolynomial.isPure_segreQuotientHom`) it is a pure subring of

`R[s₀, s₁, t₀₀, t₀₁, t₁₀, t₁₁] / (s₀ s₁ (t₀₀ t₁₁ - t₀₁ t₁₀) - c)`.

For a lexicographic order in which `t₀₀` is the largest variable, the relation is monic with
squarefree leading monomial `s₀ s₁ t₀₀ t₁₁`. Hence this ring is free over `R`, and reduced if `R`
is, and both flatness and reducedness descend to the pure subring.

## Main results

* `Matrix.CyclicCoordinateRing.flat_two_fin_two`: the coordinate ring is flat.
* `Matrix.CyclicCoordinateRing.isReduced_two_fin_two`: it is reduced if `R` is reduced.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, where such pairs of matrices of every size arise as local equations of the standard
  local models of `GL_h`. The argument given here for size two is different.
-/

public section

open MvPolynomial

namespace Matrix.CyclicCoordinateRing

universe u

variable {R : Type u} [CommRing R] (c : R)

/-! ### The ambient ring -/

/-- If the exponent of some variable is larger in `d` than in `e`, then `X^d - X^e - c` is monic
with leading monomial `X^d` for some monomial order. -/
private theorem exists_monic_binomial_sub_C [Nontrivial R] {σ : Type} [Finite σ]
    {d e : σ →₀ ℕ} {i : σ} (h : e i < d i) :
    ∃ o : MonomialOrder.{0, 0} σ, o.Monic (monomial d 1 - monomial e 1 - C c) ∧
      o.degree (monomial d 1 - monomial e 1 - C c) = d := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin σ
  have : NeZero n := ⟨by rintro rfl; exact (f i).elim0⟩
  -- the lexicographic order for a linear order of the variables in which `i` comes first
  let : LinearOrder σ := .lift' _ (f.trans (Equiv.swap (f i) 0)).injective
  have hi (j : σ) : i ≤ j := by
    -- the order is pulled back along this composite, by definition
    change Equiv.swap (f i) 0 (f i) ≤ _
    rw [Equiv.swap_apply_left]
    exact Fin.zero_le _
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let o : MonomialOrder σ := .lex
  have hed : o.toSyn e < o.toSyn d :=
    Finsupp.Lex.lt_iff.2 ⟨i, fun j hj ↦ absurd (hi j) hj.not_ge, h⟩
  have hd : o.toSyn (o.degree (monomial e 1 + C c)) <
      o.toSyn (o.degree (monomial d (1 : R))) := by
    classical
    rw [o.degree_monomial, ite_eq_right one_ne_zero]
    refine (o.degree_add_le).trans_lt (max_lt ?_ ?_)
    · rw [o.degree_monomial, ite_eq_right one_ne_zero]
      exact hed
    · rw [o.degree_C, map_zero, o.toSyn_lt_iff_ne_zero]
      rintro rfl
      exact Nat.not_lt_zero _ h
  refine ⟨o, ?_, ?_⟩
  · rw [MonomialOrder.Monic, sub_sub, o.leadingCoeff_sub_of_lt hd]
    exact o.monic_monomial_one
  · classical rw [sub_sub, o.degree_sub_of_lt hd, o.degree_monomial, ite_eq_right one_ne_zero]

/-- The exponent of the monomial `s₀ t₀₀ s₁ t₁₁`. -/
private noncomputable def diagExponent : Fin 2 ⊕ Fin 2 × Fin 2 →₀ ℕ :=
  .single (.inl 0) 1 + .single (.inr (0, 0)) 1 + (.single (.inl 1) 1 + .single (.inr (1, 1)) 1)

/-- The exponent of the monomial `s₀ t₀₁ s₁ t₁₀`. -/
private noncomputable def antidiagExponent : Fin 2 ⊕ Fin 2 × Fin 2 →₀ ℕ :=
  .single (.inl 0) 1 + .single (.inr (0, 1)) 1 + (.single (.inl 1) 1 + .single (.inr (1, 0)) 1)

/-- The polynomial `s₀ s₁ (t₀₀ t₁₁ - t₀₁ t₁₀) - c`. -/
private noncomputable def ambientRel : MvPolynomial (Fin 2 ⊕ Fin 2 × Fin 2) R :=
  monomial diagExponent 1 - monomial antidiagExponent 1 - C c

private theorem exists_monic_ambientRel [Nontrivial R] :
    ∃ o : MonomialOrder.{0, 0} (Fin 2 ⊕ Fin 2 × Fin 2),
      o.Monic (ambientRel c) ∧ ∀ i, o.degree (ambientRel c) i ≤ 1 := by
  obtain ⟨o, ho, hdeg⟩ := exists_monic_binomial_sub_C c (d := diagExponent) (e := antidiagExponent)
    (i := .inr (0, 0)) (by simp [diagExponent, antidiagExponent])
  refine ⟨o, ho, fun i ↦ ?_⟩
  rw [ambientRel, hdeg]
  revert i
  simp [diagExponent, Finsupp.single_apply]

/-- The ring `R[s₀, s₁, t₀₀, t₀₁, t₁₀, t₁₁] / (s₀ s₁ (t₀₀ t₁₁ - t₀₁ t₁₀) - c)` is flat over `R`. -/
private theorem flat_ambient : Module.Flat R (MvPolynomial (Fin 2 ⊕ Fin 2 × Fin 2) R ⧸
    Ideal.span {ambientRel c}) := by
  cases subsingleton_or_nontrivial R
  · infer_instance
  · obtain ⟨o, ho, -⟩ := exists_monic_ambientRel c
    have := ho.free_quotient_span_singleton
    infer_instance

/-- The same ring is reduced if `R` is reduced. -/
private theorem isReduced_ambient [IsReduced R] :
    IsReduced (MvPolynomial (Fin 2 ⊕ Fin 2 × Fin 2) R ⧸ Ideal.span {ambientRel c}) := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (MvPolynomial (Fin 2 ⊕ Fin 2 × Fin 2) R ⧸
      Ideal.span {ambientRel c})
    infer_instance
  · obtain ⟨o, ho, hdeg⟩ := exists_monic_ambientRel c
    exact ho.isReduced_quotient_span_singleton hdeg

/-! ### The pure subring -/

/-- The ring of generic `2 × 4` matrices of rank at most one, with columns indexed by
`Fin 2 × Fin 2`. -/
private abbrev RankOneRing (R : Type u) [CommRing R] : Type u :=
  MvPolynomial (Fin 2 × (Fin 2 × Fin 2)) R ⧸ determinantalIdeal R (Fin 2) (Fin 2 × Fin 2) (Fin 2)

/-- The equation `x₀₀ x'₁₁ - x₀₁ x'₁₀ = c` between the rows `x` and `x'` of the matrix. -/
private noncomputable def rankOneRel : RankOneRing R :=
  Ideal.Quotient.mk _
    (X (0, (0, 0)) * X (1, (1, 1)) - X (0, (0, 1)) * X (1, (1, 0)) - C c)

private theorem segreQuotientHom_rankOneRel :
    segreQuotientHom R (Fin 2) (Fin 2 × Fin 2) (rankOneRel c) = ambientRel c := by
  rw [rankOneRel, segreQuotientHom_mk, ambientRel]
  simp only [map_sub, map_mul, segreHom_X, ← algebraMap_eq, AlgHom.commutes]
  simp only [X, monomial_mul_monomial, one_mul, diagExponent, antidiagExponent]

/-- The quotient of the ring of generic `2 × 4` matrices of rank at most one by this equation. By
the Segre homomorphism it is a pure subring of the ambient ring. -/
private abbrev PureSubring : Type u :=
  RankOneRing R ⧸ Ideal.span {rankOneRel c}

private noncomputable instance : CommRing (PureSubring c) := Ideal.Quotient.commRing _

private theorem map_span_rankOneRel : (Ideal.span {rankOneRel c}).map
    (segreQuotientHom R (Fin 2) (Fin 2 × Fin 2) : RankOneRing R →+* _) =
      Ideal.span {ambientRel c} := by
  rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, segreQuotientHom_rankOneRel]

private theorem flat_pureSubring : Module.Flat R (PureSubring c) := by
  have h := (isPure_segreQuotientHom R (Fin 2) (Fin 2 × Fin 2)).quotientMap
    (Ideal.span {rankOneRel c})
  refine RingHom.flat_algebraMap_iff.1 (.of_comp_of_isPure ?_ h)
  have hR := flat_ambient c
  rw [← map_span_rankOneRel, ← RingHom.flat_algebraMap_iff] at hR
  convert hR
  exact (Ideal.quotientMapₐ _ (segreQuotientHom R (Fin 2) (Fin 2 × Fin 2))
    Ideal.le_comap_map).comp_algebraMap

private theorem isReduced_pureSubring [IsReduced R] : IsReduced (PureSubring c) := by
  have h := (isPure_segreQuotientHom R (Fin 2) (Fin 2 × Fin 2)).quotientMap
    (Ideal.span {rankOneRel c})
  have hR := isReduced_ambient c
  rw [← map_span_rankOneRel] at hR
  exact isReduced_of_injective _ h.injective

/-! ### The coordinate ring is a retract of the pure subring -/

/-- If `M N = N M = c` for `2 × 2` matrices, then the entries of `M` and of `adj N` are the rows of
a `2 × 4` matrix whose `2 × 2` minors vanish. -/
private theorem mul_adjugate_apply_comm {A : Type*} [CommRing A] {M N : Matrix (Fin 2) (Fin 2) A}
    {c : A} (h : M * N = c • 1) (h' : N * M = c • 1) (p p' : Fin 2 × Fin 2) :
    M p.1 p.2 * adjugate N p'.1 p'.2 = M p'.1 p'.2 * adjugate N p.1 p.2 := by
  have e (i j) := congr_fun₂ h i j
  have e' (i j) := congr_fun₂ h' i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false,
    mul_one, mul_zero] at e e'
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := p'
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, adjugate_fin_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] <;> grind

/-- The class in the pure subring of an entry of the generic `2 × 4` matrix. -/
private noncomputable def entry (i : Fin 2) (p : Fin 2 × Fin 2) : PureSubring c :=
  Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (X (i, p)))

private theorem entry_mul_comm (p p' : Fin 2 × Fin 2) :
    entry c 0 p * entry c 1 p' = entry c 0 p' * entry c 1 p := by
  simp only [entry, ← map_mul]
  refine congrArg _ (Ideal.Quotient.eq.2 ?_)
  have := mvPolynomialMinor_mem_determinantalIdeal (R := R) ![(0 : Fin 2), 1] ![p, p']
  rw [mvPolynomialMinor_eq_det_submatrix, det_fin_two] at this
  simpa using this

private theorem entry_mul_sub : entry c 0 (0, 0) * entry c 1 (1, 1) -
    entry c 0 (0, 1) * entry c 1 (1, 0) = algebraMap R (PureSubring c) c := by
  rw [← sub_eq_zero, ← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, algebraMap_eq]
  simp only [entry, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- The pair `(A, adj X)` over the pure subring, where `A` and `X` have the two rows as
entries. -/
private noncomputable def pair : Fin 2 → Matrix (Fin 2) (Fin 2) (PureSubring c) :=
  ![of fun x y ↦ entry c 0 (x, y), adjugate (of fun x y ↦ entry c 1 (x, y))]

private theorem cyclicBlockMatrix_pair_pow :
    cyclicBlockMatrix (pair c) ^ 2 = algebraMap R (PureSubring c) c • 1 := by
  have h := entry_mul_sub c
  have h' := entry_mul_comm c
  rw [cyclicBlockMatrix_pow_two_eq_smul_one_iff, pair, cons_val_zero, cons_val_one,
    cons_val_fin_one, adjugate_fin_two]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- The pair of rows over the coordinate ring given by the entries of `A` and of `adj B`. -/
private noncomputable def row (p : Fin 2 × (Fin 2 × Fin 2)) : CyclicCoordinateRing R 2 (Fin 2) c :=
  (![universal R 2 (Fin 2) c 0, adjugate (universal R 2 (Fin 2) c 1)] : Fin 2 → Matrix _ _ _)
    p.1 p.2.1 p.2.2

private theorem row_mul_comm (i i' : Fin 2) (p p' : Fin 2 × Fin 2) :
    row c (i, p) * row c (i', p') = row c (i, p') * row c (i', p) := by
  obtain ⟨h, h'⟩ := cyclicBlockMatrix_pow_two_eq_smul_one_iff.1
    (cyclicBlockMatrix_universal_pow R 2 (Fin 2) c)
  have key := mul_adjugate_apply_comm h h'
  fin_cases i <;> fin_cases i'
  · exact mul_comm _ _
  · exact key p p'
  · exact (mul_comm _ _).trans ((key p' p).trans (mul_comm _ _))
  · exact mul_comm _ _

private theorem determinantalIdeal_le_ker : determinantalIdeal R (Fin 2) (Fin 2 × Fin 2) (Fin 2) ≤
    RingHom.ker (aeval (R := R) (row c)).toRingHom := by
  refine determinantalIdeal_le_iff.2 fun i p ↦ ?_
  rw [mvPolynomialMinor_eq_det_submatrix, det_fin_two, RingHom.mem_ker, map_sub, sub_eq_zero]
  simp only [submatrix_apply, mvPolynomialX_apply, map_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_X]
  exact row_mul_comm c _ _ _ _

private theorem aeval_row_rankOneRel : aeval (R := R) (row c)
    (X (0, (0, 0)) * X (1, (1, 1)) - X (0, (0, 1)) * X (1, (1, 0)) - C c) = 0 := by
  have h := congr_fun₂ (cyclicBlockMatrix_pow_two_eq_smul_one_iff.1
    (cyclicBlockMatrix_universal_pow R 2 (Fin 2) c)).1 0 0
  simp only [map_sub, map_mul, aeval_X, aeval_C]
  simp [row, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
  grind

/-- The homomorphism from the pure subring to the coordinate ring given by the rows `A` and
`adj B`. -/
private noncomputable def pureSubringHom : PureSubring c →ₐ[R] CyclicCoordinateRing R 2 (Fin 2) c :=
  Ideal.Quotient.liftₐ _ (Ideal.Quotient.liftₐ _ (aeval (row c)) (determinantalIdeal_le_ker c))
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, rankOneRel]
      exact mul_eq_zero_of_right _ (aeval_row_rankOneRel c)

private theorem pureSubringHom_entry (i : Fin 2) (p : Fin 2 × Fin 2) :
    pureSubringHom c (entry c i p) = row c (i, p) :=
  aeval_X _ _

private theorem pureSubringHom_pair (i x y : Fin 2) :
    pureSubringHom c (pair c i x y) = universal R 2 (Fin 2) c i x y := by
  have h (j x y) : pureSubringHom c (entry c j (x, y)) = row c (j, (x, y)) :=
    pureSubringHom_entry c j _
  fin_cases i
  · exact h 0 x y
  · fin_cases x <;> fin_cases y <;> simp [pair, adjugate_fin_two, h, row]

/-- **Flatness for pairs of `2 × 2` matrices.** The coordinate ring of the scheme of pairs `(A, B)`
of `2 × 2` matrices with `A B = B A = c` is flat, for every commutative ring `R` and every
`c ∈ R`. -/
instance flat_two_fin_two : Module.Flat R (CyclicCoordinateRing R 2 (Fin 2) c) :=
  have := flat_pureSubring c
  flat_of_map_eq_universal (cyclicBlockMatrix_pair_pow c) (pureSubringHom_pair c)

/-- **Reducedness for pairs of `2 × 2` matrices.** The coordinate ring of the scheme of pairs
`(A, B)` of `2 × 2` matrices with `A B = B A = c` over a reduced ring is reduced, for every `c`. -/
instance isReduced_two_fin_two [IsReduced R] : IsReduced (CyclicCoordinateRing R 2 (Fin 2) c) :=
  have := isReduced_pureSubring c
  isReduced_of_map_eq_universal (cyclicBlockMatrix_pair_pow c) (pureSubringHom_pair c)

end Matrix.CyclicCoordinateRing
