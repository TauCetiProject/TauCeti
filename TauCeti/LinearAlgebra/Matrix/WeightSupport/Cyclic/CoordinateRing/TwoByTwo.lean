/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.CoordinateRing.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.MonomialOrder
import TauCeti.RingTheory.MvPolynomial.Segre
import TauCeti.RingTheory.RingHom.Quotient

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
  obtain ⟨o, ho, hdeg⟩ := MonomialOrder.exists_monic_monomial_sub_monomial_sub_C (d := diagExponent)
    (e := antidiagExponent) (i := .inr (0, 0)) (by simp [diagExponent, antidiagExponent]) 1 c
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
  have h := RingHom.IsPure.isStableUnderBaseChange.quotientMap _ (Ideal.span {rankOneRel c})
    (isPure_segreQuotientHom R (Fin 2) (Fin 2 × Fin 2))
  refine RingHom.flat_algebraMap_iff.1 (.of_comp_of_isPure ?_ h)
  have hR := flat_ambient c
  rw [← map_span_rankOneRel, ← RingHom.flat_algebraMap_iff] at hR
  convert hR
  ext x
  rw [RingHom.comp_apply, ← Ideal.Quotient.mk_algebraMap, Ideal.quotientMap_mk, RingHom.coe_coe,
    AlgHom.commutes, Ideal.Quotient.mk_algebraMap]

private theorem isReduced_pureSubring [IsReduced R] : IsReduced (PureSubring c) := by
  have h := RingHom.IsPure.isStableUnderBaseChange.quotientMap _ (Ideal.span {rankOneRel c})
    (isPure_segreQuotientHom R (Fin 2) (Fin 2 × Fin 2))
  have hR := isReduced_ambient c
  rw [← map_span_rankOneRel] at hR
  exact isReduced_of_injective _ h.injective

/-! ### The coordinate ring is a retract of the pure subring -/

/-- The class in the pure subring of an entry of the generic `2 × 4` matrix. -/
private noncomputable def entry (i : Fin 2) (p : Fin 2 × Fin 2) : PureSubring c :=
  Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (X (i, p)))

private theorem entry_mul_comm (p p' : Fin 2 × Fin 2) :
    entry c 0 p * entry c 1 p' = entry c 0 p' * entry c 1 p := by
  simp only [entry, ← map_mul (Ideal.Quotient.mk (Ideal.span {rankOneRel c}))]
  rw [mk_determinantalIdeal_X_mul_X]

private theorem entry_mul_sub : entry c 0 (0, 0) * entry c 1 (1, 1) -
    entry c 0 (0, 1) * entry c 1 (1, 0) = algebraMap R (PureSubring c) c := by
  rw [← sub_eq_zero, ← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, algebraMap_eq]
  simp only [entry, ← map_mul, ← map_sub]
  rw [← rankOneRel, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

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

private theorem row_zero (p : Fin 2 × Fin 2) :
    row c (0, p) = universal R 2 (Fin 2) c 0 p.1 p.2 := by
  rw [row, cons_val_zero]

private theorem row_one (p : Fin 2 × Fin 2) :
    row c (1, p) = adjugate (universal R 2 (Fin 2) c 1) p.1 p.2 := by
  rw [row, cons_val_one, cons_val_fin_one]

private theorem row_mul_comm (i i' : Fin 2) (p p' : Fin 2 × Fin 2) :
    row c (i, p) * row c (i', p') = row c (i, p') * row c (i', p) := by
  obtain ⟨h, h'⟩ := cyclicBlockMatrix_pow_two_eq_smul_one_iff.1
    (cyclicBlockMatrix_universal_pow R 2 (Fin 2) c)
  have key (p p') := det_of_apply_adjugate_apply_eq_zero h h' p p'
  simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    sub_eq_zero, ← row_zero, ← row_one] at key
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
  simp [row_zero, row_one, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
  grind

/-- The homomorphism from the pure subring to the coordinate ring given by the rows `A` and
`adj B`. -/
private noncomputable def pureSubringHom : PureSubring c →ₐ[R] CyclicCoordinateRing R 2 (Fin 2) c :=
  Ideal.Quotient.liftₐ _ (Ideal.Quotient.liftₐ _ (aeval (row c))
      fun _ hx ↦ RingHom.mem_ker.1 (determinantalIdeal_le_ker c hx))
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, rankOneRel, ← Ideal.Quotient.mkₐ_eq_mk R,
        ← AlgHom.comp_apply _ (Ideal.Quotient.mkₐ R _), Ideal.Quotient.liftₐ_comp,
        aeval_row_rankOneRel, mul_zero]

private theorem pureSubringHom_entry (i : Fin 2) (p : Fin 2 × Fin 2) :
    pureSubringHom c (entry c i p) = row c (i, p) := by
  rw [pureSubringHom, entry, ← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp, ← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp, aeval_X]

private theorem pureSubringHom_pair (i x y : Fin 2) :
    pureSubringHom c (pair c i x y) = universal R 2 (Fin 2) c i x y := by
  fin_cases i
  · simp [pair, pureSubringHom_entry, row_zero]
  · fin_cases x <;> fin_cases y <;>
      simp [pair, adjugate_fin_two, pureSubringHom_entry, row_one]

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
