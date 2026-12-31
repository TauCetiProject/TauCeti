/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.WordMonomial
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Data.Sym.Content
import TauCeti.Data.Finsupp.MapDomain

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
pairwise orthogonal idempotents
(`TauCeti.DiagonalizableGroup.orthogonalIdempotents_convPrecomp_monoidCoeff`). Since the counit
of `R[ℕ^ι]` is the sum of all coefficients, the `e_α` with `α` of degree `d` sum to the identity
of `S_R(ι, d)`.

On a polynomial representation `M` of degree `d`, that is a right comodule over the homogeneous
coordinates of degree `d`, the Schur algebra acts by contraction of the coaction. There `e_α`
acts as the projection onto the weight space of weight `α` for the diagonal matrices, so its
image is that weight space. This is the case `π = homogeneousDiagonalCoalgHom` of the
corresponding statements for an arbitrary coalgebra map `π` to a monoid algebra, such as
`TauCeti.DiagonalizableGroup.range_convolutionAction_convPrecomp_monoidCoeff`.

The weight spaces here are defined by the coaction corestricted along the diagonal coordinate map,
not by the action of points. Everything holds over an arbitrary commutative ring, including a
finite field, where the diagonal matrices with entries in the field can fail to distinguish
distinct weights.

## Main declarations

* `TauCeti.SchurAlgebra.weightIdempotent`: the weight idempotent `e_α`.
* `TauCeti.SchurAlgebra.weightIdempotent_eq_basis`: for `α` of degree `d`, `e_α` is the dual
  basis element of the diagonal monomial `∏ₐ Xₐₐ^{αₐ}`.
* `TauCeti.SchurAlgebra.weightIdempotent_mul_apply_homogeneousWordMonomial` and
  `TauCeti.SchurAlgebra.mul_weightIdempotent_apply_homogeneousWordMonomial`: multiplication by
  `e_α` keeps the values on the word monomials `x_{I,J}` whose row word `I`, respectively column
  word `J`, has content `α`.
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

/-- The weight idempotent `e_α` takes the value `1` on the diagonal monomial `∏ₐ Xₐₐ^{αₐ}`
and `0` on every other matrix monomial. -/
@[simp]
theorem weightIdempotent_apply_basis (α : ι →₀ ℕ) (s : {s : ι × ι →₀ ℕ // s.degree = d}) :
    weightIdempotent R ι d α (homogeneousSubcoalgebraBasis R ι d s) =
      if s.val = α.mapDomain (fun i ↦ (i, i)) then 1 else 0 := by
  rw [weightIdempotent_apply, coe_homogeneousSubcoalgebraBasis, diagonalBialgHom_monomial]
  by_cases hd : ∀ ij ∈ s.val.support, ij.1 = ij.2
  · simp only [eq_true hd, Finsupp.eq_mapDomain_diag_iff, true_and, ite_true]
    by_cases hα : s.val.mapDomain Prod.fst = α <;> simp [hα]
  · simp only [eq_false hd, Finsupp.eq_mapDomain_diag_iff, false_and, ite_false]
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
@[simp]
theorem weightIdempotent_eq_zero {α : ι →₀ ℕ} (hα : α.degree ≠ d) :
    weightIdempotent R ι d α = 0 := by
  refine (basis R ι d).ext_elem fun s ↦ ?_
  rw [basis_repr_apply, weightIdempotent_apply_basis, map_zero, zero_apply,
    ite_eq_right_iff]
  intro h
  exact absurd (by simpa [h] using s.property) hα

/-- **The weight idempotents are orthogonal idempotents.** -/
theorem orthogonalIdempotents_weightIdempotent :
    OrthogonalIdempotents (weightIdempotent R ι d) :=
  (DiagonalizableGroup.orthogonalIdempotents_convPrecomp_monoidCoeff
    (homogeneousDiagonalCoalgHom R ι d)).embedding Multiplicative.ofAdd.toEmbedding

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
  rw [map_sum, sum_apply]
  simp only [basis_repr_apply, weightIdempotent_apply_basis, Finsupp.eq_mapDomain_diag_iff]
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

/-! ### Weight idempotents on word monomials -/

section WordMonomial

variable {R ι d}

/-- The weight idempotent `e_α` takes the value `1` on the word monomial `x_{I,I}` of a word `I`
of content `α`, and `0` on every other word monomial. -/
@[simp]
theorem weightIdempotent_apply_homogeneousWordMonomial (α : ι →₀ ℕ) (I J : Fin d → ι) :
    weightIdempotent R ι d α (homogeneousWordMonomial R ι I J) =
      if I = J ∧ Sym.content I = α then 1 else 0 := by
  rw [homogeneousWordMonomial_eq_basis, weightIdempotent_apply_basis, Sym.content_def]
  refine if_congr ?_ rfl rfl
  dsimp only
  constructor
  · intro h
    obtain ⟨hdiag, hα⟩ := (Finsupp.eq_mapDomain_diag_iff _ _).1 h
    refine ⟨funext fun t ↦ hdiag (I t, J t) ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, wordPairCount_apply]
      exact Finset.card_ne_zero_of_mem (a := t) (by simp)
    · simpa [wordPairCount_def, Finsupp.mapDomain_finsetSum] using hα
  · rintro ⟨rfl, rfl⟩
    simp [wordPairCount_def, Finsupp.mapDomain_finsetSum]

/-- Left multiplication by the weight idempotent `e_α` keeps the values on the word monomials
`x_{I,J}` whose row word `I` has content `α`, and annihilates the others. -/
theorem weightIdempotent_mul_apply_homogeneousWordMonomial (α : ι →₀ ℕ) (f : SchurAlgebra R ι d)
    (I J : Fin d → ι) :
    (weightIdempotent R ι d α * f) (homogeneousWordMonomial R ι I J) =
      if Sym.content I = α then f (homogeneousWordMonomial R ι I J) else 0 := by
  rw [mul_apply_homogeneousWordMonomial, Finset.sum_eq_single I]
  · simp
  · intro K _ hK
    simp [hK.symm]
  · simp

/-- Right multiplication by the weight idempotent `e_α` keeps the values on the word monomials
`x_{I,J}` whose column word `J` has content `α`, and annihilates the others. -/
theorem mul_weightIdempotent_apply_homogeneousWordMonomial (α : ι →₀ ℕ) (f : SchurAlgebra R ι d)
    (I J : Fin d → ι) :
    (f * weightIdempotent R ι d α) (homogeneousWordMonomial R ι I J) =
      if Sym.content J = α then f (homogeneousWordMonomial R ι I J) else 0 := by
  rw [mul_apply_homogeneousWordMonomial, Finset.sum_eq_single J]
  · simp
  · intro K _ hK
    simp [hK]
  · simp

end WordMonomial

/-! ### The action on polynomial representations -/

section Comodule

variable {R ι d} {M : Type*} [AddCommMonoid M] [Module R M]
  [Comodule R (homogeneousSubcoalgebra R ι d).toSubmodule M]

/-- On a polynomial representation of degree `d`, the weight idempotent `e_α` acts as the
projection onto the `α`-weight component for the diagonal matrices. -/
theorem convolutionAction_weightIdempotent_eq_weightProj (α : ι →₀ ℕ) :
    letI := Comodule.Corestrict (M := M) (homogeneousDiagonalCoalgHom R ι d)
    Comodule.convolutionAction (M := M) (weightIdempotent R ι d α) =
      Comodule.weightProj R (Multiplicative (ι →₀ ℕ)) M (.ofAdd α) :=
  DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff M _ _

/-- The weight idempotent `e_α` maps a polynomial representation of degree `d` into its
`α`-weight space for the diagonal matrices. -/
theorem convolutionAction_weightIdempotent_mem_weightSpace (α : ι →₀ ℕ) (m : M) :
    Comodule.convolutionAction (weightIdempotent R ι d α) m ∈
      DiagonalizableGroup.weightSpace M (homogeneousDiagonalCoalgHom R ι d) (.ofAdd α) :=
  DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace _ _ m

/-- The weight idempotent `e_α` fixes the `α`-weight space for the diagonal matrices. -/
theorem convolutionAction_weightIdempotent_of_mem {α : ι →₀ ℕ} {m : M}
    (hm : m ∈ DiagonalizableGroup.weightSpace M (homogeneousDiagonalCoalgHom R ι d) (.ofAdd α)) :
    Comodule.convolutionAction (weightIdempotent R ι d α) m = m :=
  DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_of_mem hm

/-- The weight idempotent `e_α` kills the `β`-weight space for the diagonal matrices when
`β ≠ α`. -/
theorem convolutionAction_weightIdempotent_of_mem_of_ne {α β : ι →₀ ℕ} (hne : α ≠ β) {m : M}
    (hm : m ∈ DiagonalizableGroup.weightSpace M (homogeneousDiagonalCoalgHom R ι d) (.ofAdd β)) :
    Comodule.convolutionAction (weightIdempotent R ι d α) m = 0 :=
  DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne
    (Multiplicative.ofAdd.injective.ne hne) hm

/-- **On a polynomial representation of degree `d`, the image of the weight idempotent `e_α` is
the `α`-weight space for the diagonal matrices.** -/
theorem range_convolutionAction_weightIdempotent (α : ι →₀ ℕ) :
    LinearMap.range (Comodule.convolutionAction (M := M) (weightIdempotent R ι d α)) =
      DiagonalizableGroup.weightSpace M (homogeneousDiagonalCoalgHom R ι d) (.ofAdd α) :=
  DiagonalizableGroup.range_convolutionAction_convPrecomp_monoidCoeff M _ _

end Comodule

end TauCeti.SchurAlgebra
