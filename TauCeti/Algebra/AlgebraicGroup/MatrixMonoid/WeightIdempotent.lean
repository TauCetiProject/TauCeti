/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.SchurAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic

/-!
# The weight idempotents of the Schur algebra

For a weak composition `α : ι →₀ ℕ` of `d`, the weight idempotent `e_α` of the Schur algebra
`S_R(ι, d)` is the element of the dual monomial basis dual to the diagonal monomial
`∏ₐ Xₐₐ^{αₐ}`. Equivalently, `e_α` restricts a homogeneous coordinate of degree `d` to the
diagonal matrices and takes the coefficient of `tᵅ`: it is the pullback of the coefficient
functional of `tᵅ` on `R[ℕ^ι]` along the diagonal coordinate map
`TauCeti.MatrixMonoid.homogeneousDiagonalCoalgHom`. We take the second description as the
definition, for every `α`; then `e_α = 0` unless `α` has degree `d`.

Since every `tᵅ` is group-like, the coefficient functionals are orthogonal idempotents for
convolution, and pulling back along a coalgebra map preserves convolution. Hence the `e_α` are
pairwise orthogonal idempotents. Since the counit of `R[ℕ^ι]` is the sum of all coefficients,
the `e_α` with `α` of degree `d` sum to the identity of `S_R(ι, d)`.

On a polynomial representation `M` of degree `d`, that is a right comodule over the homogeneous
coordinates of degree `d`, the Schur algebra acts by contraction of the coaction. There `e_α`
acts as the projection onto the weight space of weight `α` for the diagonal matrices, so its
image is that weight space. Everything holds over an arbitrary commutative ring, including
finite fields, where the diagonal matrices with entries in the base field do not separate the
weights.

## Main declarations

* `TauCeti.SchurAlgebra.weightIdempotent`: the weight idempotent `e_α`.
* `TauCeti.SchurAlgebra.weightIdempotent_eq_basis`: for `α` of degree `d`, `e_α` is the dual
  basis element of the diagonal monomial `∏ₐ Xₐₐ^{αₐ}`.
* `TauCeti.SchurAlgebra.completeOrthogonalIdempotents_weightIdempotent`: the `e_α` with `α` of
  degree `d` form a complete family of orthogonal idempotents.
* `TauCeti.SchurAlgebra.range_convolutionAction_weightIdempotent`: on a polynomial
  representation of degree `d`, the image of `e_α` is the `α`-weight space of the diagonal
  matrices.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, Lecture Notes in Math. 830, Chapter 3.
-/

public section

open MvPolynomial WithConv

namespace TauCeti.SchurAlgebra

open MatrixMonoid

variable (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ)

/-- The weight idempotent `e_α` of the Schur algebra: restrict a homogeneous coordinate to the
diagonal matrices and take the coefficient of `tᵅ`. It is zero unless `α` has degree `d`. -/
noncomputable def weightIdempotent (α : ι →₀ ℕ) : SchurAlgebra R ι d :=
  (homogeneousDiagonalCoalgHom R ι d).convPrecomp
    (toConv (Comodule.monoidCoeff R (Multiplicative (ι →₀ ℕ)) (.ofAdd α)))

/-- The weight idempotent `e_α` evaluates a homogeneous coordinate by restricting it to the
diagonal matrices and taking the coefficient of `tᵅ`. -/
theorem weightIdempotent_apply (α : ι →₀ ℕ) (x : (homogeneousSubcoalgebra R ι d).toSubmodule) :
    weightIdempotent R ι d α x = (diagonalBialgHom R ι x).coeff (.ofAdd α) := by
  simp [weightIdempotent]

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix exponent is the diagonal exponent of `α` exactly when it is supported on the
diagonal and its row content is `α`. -/
private theorem eq_mapDomain_diag_iff (s : ι × ι →₀ ℕ) (α : ι →₀ ℕ) :
    s = α.mapDomain (fun i ↦ (i, i)) ↔
      (∀ ij ∈ s.support, ij.1 = ij.2) ∧ s.mapDomain Prod.fst = α := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun ij hij ↦ ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hij)
      rfl
    · rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
  · rintro ⟨hs, rfl⟩
    rw [← Finsupp.mapDomain_comp]
    conv_lhs => rw [← Finsupp.mapDomain_id (v := s)]
    exact Finsupp.mapDomain_congr rfl fun ij hij ↦ Prod.ext rfl (hs ij hij).symm

/-- The weight idempotent `e_α` takes the value `1` on the diagonal monomial `∏ₐ Xₐₐ^{αₐ}`
and `0` on every other matrix monomial. -/
@[simp]
theorem weightIdempotent_apply_basis (α : ι →₀ ℕ) (s : {s : ι × ι →₀ ℕ // s.degree = d}) :
    weightIdempotent R ι d α (homogeneousSubcoalgebraBasis R ι d s) =
      if s.val = α.mapDomain (fun i ↦ (i, i)) then 1 else 0 := by
  rw [weightIdempotent_apply, coe_homogeneousSubcoalgebraBasis, diagonalBialgHom_monomial]
  by_cases hd : ∀ ij ∈ s.val.support, ij.1 = ij.2
  · simp only [eq_true hd, eq_mapDomain_diag_iff, true_and, ite_true]
    by_cases hα : s.val.mapDomain Prod.fst = α <;> simp [hα]
  · simp only [eq_false hd, eq_mapDomain_diag_iff, false_and, ite_false]
    simp

/-- For `α` of degree `d`, the weight idempotent `e_α` is the element of the Schur basis dual to
the diagonal monomial `∏ₐ Xₐₐ^{αₐ}`. -/
theorem weightIdempotent_eq_basis {α : ι →₀ ℕ} (hα : α.degree = d) :
    weightIdempotent R ι d α =
      basis R ι d ⟨α.mapDomain (fun i ↦ (i, i)), by simpa using hα⟩ := by
  refine (basis R ι d).ext_elem fun s ↦ ?_
  rw [basis_repr_apply, basis_repr_apply, weightIdempotent_apply_basis, basis_apply]
  simp [Subtype.ext_iff]

/-- The weight idempotent `e_α` vanishes unless `α` has degree `d`. -/
theorem weightIdempotent_eq_zero {α : ι →₀ ℕ} (hα : α.degree ≠ d) :
    weightIdempotent R ι d α = 0 := by
  refine (basis R ι d).ext_elem fun s ↦ ?_
  rw [basis_repr_apply, weightIdempotent_apply_basis, map_zero, Finsupp.zero_apply,
    ite_eq_right_iff]
  intro h
  exact absurd (by simpa [h] using s.property) hα

/-- **The weight idempotents are orthogonal idempotents.** -/
theorem orthogonalIdempotents_weightIdempotent :
    OrthogonalIdempotents (weightIdempotent R ι d) :=
  ((Comodule.orthogonalIdempotents_toConv_monoidCoeff R (Multiplicative (ι →₀ ℕ))).map
    (homogeneousDiagonalCoalgHom R ι d).convPrecomp.toRingHom).embedding
      Multiplicative.ofAdd.toEmbedding

/-- The product of two weight idempotents. -/
@[simp]
theorem weightIdempotent_mul_weightIdempotent (α β : ι →₀ ℕ) :
    weightIdempotent R ι d α * weightIdempotent R ι d β =
      if α = β then weightIdempotent R ι d α else 0 :=
  (orthogonalIdempotents_weightIdempotent R ι d).mul_eq α β

/-- **The weight idempotents of the weights of degree `d` sum to the identity.** -/
theorem sum_weightIdempotent :
    ∑ α ∈ Finset.univ.finsuppAntidiag d, weightIdempotent R ι d α = 1 := by
  refine (basis R ι d).ext_elem fun s ↦ ?_
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [basis_repr_apply, weightIdempotent_apply_basis, eq_mapDomain_diag_iff]
  have hone (x : (homogeneousSubcoalgebra R ι d).toSubmodule) :
      (1 : SchurAlgebra R ι d) x = Coalgebra.counit (R := R) (diagonalBialgHom R ι x) := by
    simp
  rw [hone, coe_homogeneousSubcoalgebraBasis, diagonalBialgHom_monomial]
  by_cases hs : ∀ ij ∈ s.val.support, ij.1 = ij.2
  · have hmem : s.val.mapDomain Prod.fst ∈ Finset.univ.finsuppAntidiag d := by
      simp [← Finsupp.degree_eq_sum, s.property]
    simp only [eq_true hs, true_and, ite_true]
    simp [Finset.sum_ite_eq, hmem]
  · simp only [eq_false hs, false_and, ite_false]
    simp

/-- **The weight idempotents of the weights of degree `d` form a complete family of orthogonal
idempotents in the Schur algebra.** -/
theorem completeOrthogonalIdempotents_weightIdempotent :
    CompleteOrthogonalIdempotents
      fun α : (Finset.univ : Finset ι).finsuppAntidiag d ↦ weightIdempotent R ι d α.val :=
  ⟨(orthogonalIdempotents_weightIdempotent R ι d).embedding (Function.Embedding.subtype _), by
    rw [Finset.sum_coe_sort]
    exact sum_weightIdempotent R ι d⟩

/-! ### The action on polynomial representations -/

section Comodule

variable {R ι d} {M : Type*} [AddCommMonoid M] [Module R M]
  [Comodule R (homogeneousSubcoalgebra R ι d).toSubmodule M]

/-- On a polynomial representation of degree `d`, the weight idempotent `e_α` acts as the
projection onto the `α`-weight component for the diagonal matrices. -/
private theorem convolutionAction_weightIdempotent_eq_weightProj (α : ι →₀ ℕ) (m : M) :
    letI := Comodule.Corestrict (M := M) (homogeneousDiagonalCoalgHom R ι d)
    Comodule.convolutionAction (weightIdempotent R ι d α) m =
      Comodule.weightProj R (Multiplicative (ι →₀ ℕ)) M (.ofAdd α) m := by
  let := Comodule.Corestrict (M := M) (homogeneousDiagonalCoalgHom R ι d)
  rw [Comodule.convolutionAction_apply, Comodule.weightProj_apply,
    Comodule.corestrict_coact_apply, LinearMap.tensorComponent_map, LinearMap.id_apply]
  simp [weightIdempotent]

/-- The weight idempotent `e_α` maps a polynomial representation of degree `d` into its
`α`-weight space for the diagonal matrices. -/
theorem convolutionAction_weightIdempotent_mem_weightSpace (α : ι →₀ ℕ) (m : M) :
    Comodule.convolutionAction (weightIdempotent R ι d α) m ∈
      DiagonalizableGroup.weightSpace M (homogeneousDiagonalCoalgHom R ι d) (.ofAdd α) := by
  let := Comodule.Corestrict (M := M) (homogeneousDiagonalCoalgHom R ι d)
  rw [convolutionAction_weightIdempotent_eq_weightProj,
    DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace]
  exact Comodule.weightProj_mem_weightSpace _ _

/-- The weight idempotent `e_α` fixes the `α`-weight space for the diagonal matrices. -/
theorem convolutionAction_weightIdempotent_of_mem {α : ι →₀ ℕ} {m : M}
    (hm : m ∈ DiagonalizableGroup.weightSpace M (homogeneousDiagonalCoalgHom R ι d) (.ofAdd α)) :
    Comodule.convolutionAction (weightIdempotent R ι d α) m = m := by
  let := Comodule.Corestrict (M := M) (homogeneousDiagonalCoalgHom R ι d)
  rw [DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace] at hm
  rw [convolutionAction_weightIdempotent_eq_weightProj]
  exact Comodule.weightProj_of_mem hm

/-- The weight idempotent `e_α` kills the `β`-weight space for the diagonal matrices when
`β ≠ α`. -/
theorem convolutionAction_weightIdempotent_of_mem_of_ne {α β : ι →₀ ℕ} (hne : α ≠ β) {m : M}
    (hm : m ∈ DiagonalizableGroup.weightSpace M (homogeneousDiagonalCoalgHom R ι d) (.ofAdd β)) :
    Comodule.convolutionAction (weightIdempotent R ι d α) m = 0 := by
  let := Comodule.Corestrict (M := M) (homogeneousDiagonalCoalgHom R ι d)
  rw [DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace] at hm
  rw [convolutionAction_weightIdempotent_eq_weightProj]
  exact Comodule.weightProj_of_mem_of_ne (Multiplicative.ofAdd.injective.ne hne) hm

/-- **On a polynomial representation of degree `d`, the image of the weight idempotent `e_α` is
the `α`-weight space for the diagonal matrices.** -/
theorem range_convolutionAction_weightIdempotent (α : ι →₀ ℕ) :
    LinearMap.range (Comodule.convolutionAction (M := M) (weightIdempotent R ι d α)) =
      DiagonalizableGroup.weightSpace M (homogeneousDiagonalCoalgHom R ι d) (.ofAdd α) := by
  refine le_antisymm ?_ fun m hm ↦ ⟨m, convolutionAction_weightIdempotent_of_mem hm⟩
  rintro _ ⟨m, rfl⟩
  exact convolutionAction_weightIdempotent_mem_weightSpace α m

end Comodule

end TauCeti.SchurAlgebra
