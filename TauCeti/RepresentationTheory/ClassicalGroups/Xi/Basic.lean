/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.MvPolynomial.ProdXSubOne
import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

/-!
# The ring `Ξₙ` of characters of the special linear group

Let `Λₙ` be the ring of symmetric polynomials in `n` variables and `eₙ = x₁ ⋯ xₙ`. The character of
a representation of `GL n` on the diagonal matrices is a symmetric function of the diagonal entries,
and the determinant has character `eₙ`; restricting to `SL n` sets `eₙ` to `1`. The quotient
`Ξₙ = Λₙ / (eₙ - 1)` (`TauCeti.Xi`) is therefore where the characters of the polynomial
representations of `GL n` restricted to `SL n` live.

Prepending a column of height `n` to a shape multiplies its Schur polynomial by `eₙ`, so in `Ξₙ` a
Schur polynomial depends only on the shape with its full columns deleted. For `n ≠ 0`, the classes
of the Schur polynomials of the shapes with fewer than `n` rows are a basis of `Ξₙ`, over every
commutative ring. For `n = 0` there is no such shape, while `Ξ₀` is the coefficient ring.

Over an infinite field, a class in `Ξₙ` is a function on the diagonal matrices of determinant one:
a symmetric polynomial vanishing at every `t` with `t₁ ⋯ tₙ = 1` is a multiple of `eₙ - 1` by a
symmetric polynomial.

## Main declarations

* `TauCeti.Xi`: the ring `Ξₙ`.
* `TauCeti.Xi.mk_symmetricDiagramSchurPoly_eq_of_rowLen_eq_add`: prepending full columns does not
  change the class of a Schur polynomial.
* `TauCeti.Xi.schurBasis`: **the Schur basis of `Ξₙ`**.
* `TauCeti.Xi.eval`: evaluation of a class at a family of units with product `1`.
* `TauCeti.Xi.mem_span_symmetricEsymm_sub_one_iff`: a symmetric polynomial lies in the ideal
  `(eₙ - 1)` exactly when it vanishes at every `t` with `t₁ ⋯ tₙ = 1`.
* `TauCeti.Xi.ext_eval`: a class is determined by its values.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2 (1999), Appendix 2 to Chapter 7, p. 445.
* The statements follow
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, by Colin Defant (Apache-2.0): the Schur basis
  is `exists_basis_xiSchur` of
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/XiSchurBasis.lean`, whose proof that the
  classes span is adapted here, and `TauCeti.Xi.mem_span_symmetricEsymm_sub_one_iff` is adapted from
  `mk_eq_zero_of_eval_eq_zero_of_prod_eq_one` of
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/VanishProdOne.lean`.
-/

public section

open MvPolynomial

namespace TauCeti

variable (n : ℕ) (R : Type*) [CommRing R]

/-- **The ring `Ξₙ = Λₙ / (eₙ - 1)`** of symmetric polynomials in `n` variables modulo `eₙ - 1`,
where `eₙ = x₁ ⋯ xₙ`. Over `ℂ` it is the ring containing the characters of the rational
representations of `SL n ℂ`: the determinant of `GL n ℂ` has character `eₙ`, and it is trivial on
`SL n ℂ`. -/
abbrev Xi : Type _ :=
  symmetricSubalgebra (Fin n) R ⧸ Ideal.span {symmetricEsymm (Fin n) R n - 1}

namespace Xi

/-- The class of `eₙ` in `Ξₙ` is `1`. -/
@[simp]
theorem mk_symmetricEsymm : (Ideal.Quotient.mk _ (symmetricEsymm (Fin n) R n) : Xi n R) = 1 := by
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Ideal.mem_span_singleton_self _

variable {n}

/-- Prepending columns of full height `n` to a shape does not change the class of its Schur
polynomial in `Ξₙ`. -/
theorem mk_symmetricDiagramSchurPoly_eq_of_rowLen_eq_add {c : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) (h : ∀ j < n, ν.rowLen j = μ.rowLen j + c) :
    (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R ν) : Xi n R) =
      Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ) := by
  rw [← symmetricEsymm_pow_mul_symmetricDiagramSchurPoly_of_rowLen_eq_add R hμ hν h, map_mul,
    map_pow, mk_symmetricEsymm, one_pow, one_mul]

/-- For a shape `μ` with at most `n` rows, the class of `s_μ` in `Ξₙ` is that of the Schur
polynomial of the shape obtained by deleting the columns of full height `n` from `μ`. -/
theorem mk_symmetricDiagramSchurPoly_detShiftShape {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R (weightOfShape n μ).detShiftShape) :
      Xi n R) = Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ) := by
  refine (mk_symmetricDiagramSchurPoly_eq_of_rowLen_eq_add R
    (weightOfShape n μ).colLen_zero_detShiftShape_le hμ
    (c := (weightOfShape n μ).detShift.toNat) fun j hj => ?_).symm
  have h := (weightOfShape n μ).natCast_rowLen_detShiftShape_add_detShift ⟨j, hj⟩
  have h0 := (DominantWeight.isPolynomial_iff_zero_le_detShift _).mp
    (isPolynomial_weightOfShape n μ)
  rw [weightOfShape_apply] at h
  dsimp only at h
  omega

/-- The linear map from the symmetric polynomials to the free module on the shapes with fewer than
`n` rows that deletes the columns of full height `n` from the shape of a Schur polynomial. It
descends to `Ξₙ`, where it separates the classes of these Schur polynomials. -/
private noncomputable def stripFullColumns (hn : n ≠ 0) :
    symmetricSubalgebra (Fin n) R →ₗ[R] {μ : YoungDiagram // μ.colLen 0 < n} →₀ R :=
  (symmetricDiagramSchurPolyBasis n R).constr R fun μ =>
    Finsupp.single ⟨(weightOfShape n μ).detShiftShape,
      (weightOfShape n μ).colLen_zero_detShiftShape_le_pred.trans_lt (Nat.pred_lt hn)⟩ 1

private theorem stripFullColumns_symmetricDiagramSchurPoly (hn : n ≠ 0) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    stripFullColumns R hn (symmetricDiagramSchurPoly n R μ) =
      Finsupp.single ⟨(weightOfShape n μ).detShiftShape,
        (weightOfShape n μ).colLen_zero_detShiftShape_le_pred.trans_lt (Nat.pred_lt hn)⟩ 1 := by
  rw [← symmetricDiagramSchurPolyBasis_apply ⟨μ, hμ⟩, stripFullColumns,
    Module.Basis.constr_basis]

/-- Multiplication by `eₙ` prepends a column of full height, so `stripFullColumns` ignores it. -/
private theorem stripFullColumns_symmetricEsymm_mul (hn : n ≠ 0)
    (f : symmetricSubalgebra (Fin n) R) :
    stripFullColumns R hn (symmetricEsymm (Fin n) R n * f) = stripFullColumns R hn f := by
  suffices h : (stripFullColumns R hn).comp (LinearMap.mulLeft R (symmetricEsymm (Fin n) R n)) =
      stripFullColumns R hn from LinearMap.congr_fun h f
  refine (symmetricDiagramSchurPolyBasis n R).ext fun μ => ?_
  -- The shape of `μ` with one more full column.
  let l := (weightOfShape n μ).shift 1
  have hl : l.IsPolynomial := l.isPolynomial_def.mpr fun i => by
    simp only [l, DominantWeight.shift_apply, weightOfShape_apply]
    omega
  have hmul := symmetricEsymm_pow_mul_symmetricDiagramSchurPoly_of_rowLen_eq_add R (c := 1)
    μ.property l.colLen_zero_shape_le
    fun j hj => (l.rowLen_shape ⟨j, hj⟩).trans (by simp [l])
  rw [pow_one] at hmul
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, symmetricDiagramSchurPolyBasis_apply]
  rw [hmul, stripFullColumns_symmetricDiagramSchurPoly R hn l.colLen_zero_shape_le,
    stripFullColumns_symmetricDiagramSchurPoly R hn μ.property]
  simp only [weightOfShape_shape hl, l, DominantWeight.detShiftShape_shift]

/-- The classes in `Ξₙ` of the Schur polynomials of the shapes with fewer than `n` rows are linearly
independent. -/
theorem linearIndependent_mk_symmetricDiagramSchurPoly :
    LinearIndependent R fun μ : {μ : YoungDiagram // μ.colLen 0 < n} =>
      (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ) : Xi n R) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty {μ : YoungDiagram // μ.colLen 0 < 0} := ⟨fun μ => Nat.not_lt_zero _ μ.property⟩
    exact linearIndependent_empty_type
  rw [linearIndependent_iff]
  intro l hl
  have hmk : Ideal.Quotient.mkₐ R (Ideal.span {symmetricEsymm (Fin n) R n - 1})
      (Finsupp.linearCombination R (fun μ : {μ : YoungDiagram // μ.colLen 0 < n} =>
        symmetricDiagramSchurPoly n R μ) l) = 0 :=
    (Finsupp.apply_linearCombination R (Ideal.Quotient.mkₐ R _).toLinearMap _ l).trans hl
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  have h := congrArg (stripFullColumns R hn) hf
  rw [mul_comm, sub_mul, one_mul, map_sub, stripFullColumns_symmetricEsymm_mul, sub_self,
    Finsupp.apply_linearCombination] at h
  refine linearIndependent_iff.mp (Finsupp.linearIndependent_single_one R _) l (Eq.trans ?_ h.symm)
  congr 2 with μ : 1
  rw [Function.comp_apply, stripFullColumns_symmetricDiagramSchurPoly R hn μ.property.le]
  simp only [DominantWeight.detShiftShape_weightOfShape (Nat.le_pred_of_lt μ.property)]

/-- For `n ≠ 0`, the classes in `Ξₙ` of the Schur polynomials of the shapes with fewer than `n` rows
span `Ξₙ`. -/
theorem span_mk_symmetricDiagramSchurPoly_eq_top (hn : n ≠ 0) :
    Submodule.span R (Set.range fun μ : {μ : YoungDiagram // μ.colLen 0 < n} =>
      (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ) : Xi n R)) = ⊤ := by
  have h := (symmetricDiagramSchurPolyBasis n R).range_eq_span_comp
    (Ideal.Quotient.mkₐ R (Ideal.span {symmetricEsymm (Fin n) R n - 1})).toLinearMap
  rw [LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective R _)] at h
  rw [eq_top_iff, h, Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  rw [Function.comp_apply, symmetricDiagramSchurPolyBasis_apply, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk, ← mk_symmetricDiagramSchurPoly_detShiftShape R μ.property]
  exact Submodule.subset_span ⟨⟨_, (weightOfShape n μ).colLen_zero_detShiftShape_le_pred.trans_lt
    (Nat.pred_lt hn)⟩, rfl⟩

/-- **The Schur basis of `Ξₙ`** for `n ≠ 0`: the classes of the Schur polynomials of the shapes with
fewer than `n` rows. -/
noncomputable def schurBasis (hn : n ≠ 0) :
    Module.Basis {μ : YoungDiagram // μ.colLen 0 < n} R (Xi n R) :=
  .mk (linearIndependent_mk_symmetricDiagramSchurPoly R)
    (span_mk_symmetricDiagramSchurPoly_eq_top R hn).ge

/-- The vectors of the Schur basis of `Ξₙ` are the classes of the Schur polynomials. -/
@[simp]
theorem schurBasis_apply (hn : n ≠ 0) (μ : {μ : YoungDiagram // μ.colLen 0 < n}) :
    schurBasis R hn μ = Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ) :=
  Module.Basis.mk_apply _ _ μ

/-! ### Evaluation at the diagonal matrices of determinant one -/

variable {R}

/-- **Evaluation of a class in `Ξₙ`** at a family of units `t` with `∏ᵢ tᵢ = 1`: the value at `t` of
any symmetric polynomial representing the class. -/
noncomputable def eval (t : Fin n → Rˣ) (ht : ∏ i, t i = 1) : Xi n R →ₐ[R] R :=
  Ideal.Quotient.liftₐ _
    ((aeval fun i => (t i : R)).comp (symmetricSubalgebra (Fin n) R).val) <| by
      have he : esymm (Fin n) R n = ∏ i, X i := by simpa using esymm_card (Fin n) R
      intro f hf
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      simp [he, ← Units.coe_prod, ht]

/-- The value at `t` of the class of a symmetric polynomial `f` is `f(t)`. -/
@[simp]
theorem eval_mk (t : Fin n → Rˣ) (ht : ∏ i, t i = 1) (f : symmetricSubalgebra (Fin n) R) :
    eval t ht (Ideal.Quotient.mk _ f) =
      MvPolynomial.eval (fun i => (t i : R)) (f : MvPolynomial (Fin n) R) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply, eval, Ideal.Quotient.liftₐ_comp,
    AlgHom.comp_apply, Subalgebra.val_apply, aeval_eq_eval]

/-- **The ideal `(eₙ - 1)`.** Over an infinite field, a symmetric polynomial lies in the ideal of
the ring of symmetric polynomials generated by `eₙ - 1` exactly when it vanishes at every point `t`
with `t₁ ⋯ tₙ = 1`. -/
theorem mem_span_symmetricEsymm_sub_one_iff {K : Type*} [Field K] [Infinite K]
    {f : symmetricSubalgebra (Fin n) K} :
    f ∈ Ideal.span {symmetricEsymm (Fin n) K n - 1} ↔
      ∀ t : Fin n → K, ∏ i, t i = 1 →
        MvPolynomial.eval t (f : MvPolynomial (Fin n) K) = 0 := by
  have he : ((symmetricEsymm (Fin n) K n - 1 : symmetricSubalgebra (Fin n) K) :
      MvPolynomial (Fin n) K) = ∏ i, X i - 1 := by simpa using esymm_card (Fin n) K
  rw [← prod_X_sub_one_dvd_iff, ← he, Ideal.mem_span_singleton]
  -- Divisibility descends to the symmetric polynomials, over which all polynomials are free.
  exact (algebraMap_dvd_algebraMap_iff_of_faithfullyFlat (B := MvPolynomial (Fin n) K)).symm

/-- Over an infinite field, a class in `Ξₙ` is determined by its values at the families `t` with
`∏ᵢ tᵢ = 1`. -/
theorem ext_eval {K : Type*} [Field K] [Infinite K] {x y : Xi n K}
    (h : ∀ (t : Fin n → Kˣ) (ht : ∏ i, t i = 1), eval t ht x = eval t ht y) : x = y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_span_symmetricEsymm_sub_one_iff]
  intro t ht
  have ht0 (i : Fin n) : t i ≠ 0 := fun hi =>
    one_ne_zero (ht ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have := h (fun i => Units.mk0 (t i) (ht0 i)) (Units.ext (by simpa [Units.coe_prod] using ht))
  simpa [sub_eq_zero] using this

end Xi

end TauCeti
