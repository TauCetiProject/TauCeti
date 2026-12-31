/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Homology.Embedding.HomEquiv
public import TauCeti.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.Matrix.CancelPair

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Algebra.Homology.ModuleCat.Finrank

/-!
# Complexes of free modules given by graded matrices

Let `ι` be a finite set of generators graded by `e : ι → A`, for an index `A` such as `ℤ` or
`ZMod n`, and let `D : Matrix ι ι R` be a square matrix over a commutative ring, read by rows: the
differential of the generator `i` is `∑ₖ D i k • k`. If `D` raises degrees by one,
`D i k ≠ 0 → e k = e i + 1`, and `D * D = 0`, then the free modules `R^{e⁻¹(a)}` on the generators
of each degree `a` form a complex for the shape `ComplexShape.up A`
(`TauCeti.gradedMatrixComplex`). Its term of degree `a` has the generators of degree `a` as a basis
(`TauCeti.gradedMatrixComplexBasis`), on which the differential is given by the rows of `D`
(`TauCeti.gradedMatrixComplex_d_basis`). Conversely, a complex whose terms have bases indexed by
the generators of each degree, on which the differential is given by the rows of `D`, is
isomorphic to `gradedMatrixComplex e D` (`TauCeti.isoGradedMatrixComplexOfBasis`), and a family of
elements `z i` of a complex, of degree `e i`, with `d (z i) = ∑ₖ D i k • z k` is a chain map out of
`gradedMatrixComplex e D` (`TauCeti.gradedMatrixComplexDesc`). In particular a bijection of the
generators preserving the degrees and the entries of the matrices identifies the two complexes
(`TauCeti.gradedMatrixComplexIsoOfEquiv`). For generators
of integer degrees `emb (ind i)`, for an embedding `emb` of the chain complexes indexed by `ℕ` into
the cochain complexes indexed by `ℤ` such as `n ↦ -n` or `n ↦ p - n`, a chain complex `C` indexed by
`ℕ` whose term of degree `n` has a basis indexed by the generators of index `n`, on which the
differential is given by the rows of `D`, is `gradedMatrixComplex` read along `emb`: the complex of
`D` is `C` extended along this embedding (`TauCeti.gradedMatrixComplexIsoExtendOfBasis`). When `A`
is an additive group, `gradedMatrixComplex e D` is exact in degree `a` exactly when every vector on
the generators of degree `a` killed by the rows of `D` is a combination of the rows of the
generators of degree `a - 1` (`TauCeti.gradedMatrixComplex_exactAt_iff`).

A degree-preserving matrix `Φ` with `D * Φ = Φ * D'` gives a chain map, again read by rows
(`TauCeti.gradedMatrixComplexHom`, `TauCeti.gradedMatrixComplexHom_f_basis`). Composition of such
chain maps is the product of their matrices (`TauCeti.gradedMatrixComplexHom_comp`), the
identity matrix gives the identity (`TauCeti.gradedMatrixComplexHom_one`), and a diagonal matrix
scales each generator by its diagonal entry (`TauCeti.gradedMatrixComplexHom_diagonal_f_basis`).
A matrix `K` lowering degrees by one with `Φ - Ψ = D * K + K * D'` gives a chain homotopy between
the maps of `Φ` and `Ψ` (`TauCeti.gradedMatrixComplexHomotopy`), so two matrices inverse to each
other up to such homotopies give a homotopy equivalence
(`TauCeti.gradedMatrixComplexHomotopyEquiv`), whose maps are the chain maps of the two matrices.

In the bases of generators, the matrix of the differential from degree `a` to degree `b` is the
transpose of the block of `D` with rows of degree `a` and columns of degree `b`
(`TauCeti.toMatrix_gradedMatrixComplex_d`), also when the generators of each degree are reordered
(`TauCeti.toMatrix_gradedMatrixComplex_d_reindex_apply`). If `D' i k = u i * D i k * (u k)⁻¹` for
units `u i`, the complex of `D'` has the matrices of the complex of `D` in its bases of generators
rescaled by `u` (`TauCeti.toMatrix_gradedMatrixComplex_d_reindex_eq_unitsSMul`), and relabelling
the generators along an equivalence does not change the matrices
(`TauCeti.toMatrix_gradedMatrixComplex_d_reindex_submatrix`).

Reading the degrees through an additive map `φ : A →+ B` sending `1` to `1`, for instance from
`ZMod n` to `ZMod m` for `m ∣ n`, folds the complex: the term of degree `b` of the complex of `D`
with the degrees `φ ∘ e` is the sum of the terms of degrees `a` over `b`, with the sum of their
differentials. It is exact in degree `b` exactly when the complex with the degrees `e` is exact in
every degree over `b` (`TauCeti.gradedMatrixComplex_exactAt_iff_forall_of_map`), and acyclic
exactly when that complex is (`TauCeti.gradedMatrixComplex_acyclic_iff_of_map`).

Gaussian elimination cancels a pair of generators `p`, `q` whose entry `a = D p q` is a unit.
Writing `D` in the block form `[[a, v], [w, N]]` with respect to the pair, over any ring, the
**Schur complement** `N - w a⁻¹ v` (`Matrix.cancelPair`, from
`TauCeti.LinearAlgebra.Matrix.CancelPair`) on the remaining generators
`{j // j ≠ p ∧ j ≠ q}` has entries `D j l - D j q * a⁻¹ * D p l`. It squares to zero when `D` does
(`Matrix.cancelPair_mul_self_eq_zero`) and raises degrees by one when `D` does
(`TauCeti.gradedMatrix_degree_cancelPair`), so it is again the differential of a complex of free
modules. The matrix `Matrix.cancelPairInclusion D p q` sending each remaining generator `j` to
`j - D j q a⁻¹ p` commutes with the differentials (`Matrix.cancelPair_mul_cancelPairInclusion`)
and gives a chain map from that complex to the complex of `D`
(`TauCeti.gradedMatrixComplexCancelPairHom`), which is how the two complexes are compared.

A matrix raising degrees by `c` vanishes when an additive map that does not kill `c` takes one
value on the degrees of all the generators (`TauCeti.gradedMatrix_eq_zero_of_map_eq`): for
instance a differential on generators whose degrees all have one parity. The complex of the zero
matrix has zero differentials (`TauCeti.gradedMatrixComplex_d_eq_zero`), so its homology is free on
the generators of each degree (`TauCeti.finrank_homology_gradedMatrixComplex_of_eq_zero`,
`TauCeti.sum_finrank_homology_gradedMatrixComplex_of_eq_zero`). More generally, the homology in
degree `a` is free on the generators of degree `a` when no nonzero entry of `D` involves them (the
lacunary principle, `TauCeti.finrank_homology_gradedMatrixComplex_of_forall_ne`), and its rank is
always at most their number (`TauCeti.finrank_homology_gradedMatrixComplex_le`,
`TauCeti.sum_finrank_homology_gradedMatrixComplex_le`).

Over a field, the total dimension of the homology of a complex homotopy equivalent to
`gradedMatrixComplex e D`, summed over any finite set of degrees, is at most the number of
generators (`TauCeti.sum_finrank_homology_le_card_of_homotopyEquiv`). This is the chain-rank
inequality behind lower bounds for the number of generators of cyclically graded complexes, for
instance the number of periodic orbits of a Hamiltonian, whose Floer complex is graded modulo twice
the minimal Chern number.

The homology does not change dimension under a field extension: for a homomorphism of fields
`φ : k →+* L`, the complex of `D.map φ`, the base change of `gradedMatrixComplex e D` to `L`, has
homology of the same dimension over `L` in every degree
(`TauCeti.finrank_homology_gradedMatrixComplex_map`), since the ranks of the blocks of `D` do not
change. So the chain-rank inequality can be read over `L` and still count the homology over `k`: a
complex of a graded matrix over `L` homotopy equivalent to the base change of
`gradedMatrixComplex e D` has at least as many generators as the total dimension of the homology of
`gradedMatrixComplex e D` over `k` (`TauCeti.sum_finrank_homology_le_card_of_homotopyEquiv_map`).
This is the form of the inequality for Floer complexes over a Novikov field, such as those of a
symplectic manifold on which the first Chern class vanishes on spheres, compared with the Morse
complex by a homotopy equivalence over the completed coefficients, where no specialization of the
coefficients back to `k` exists.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §3, on cancelling a pair of generators.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229, on the rank inequality for the Arnold conjecture.
-/

public section

noncomputable section

open CategoryTheory Matrix Module

namespace TauCeti

universe u v

section Block

variable {R : Type u} [CommRing R] {A : Type*} [DecidableEq A] {ι κ ν : Type v} [Fintype ι]
  [Fintype κ]

/-- The block of a matrix `M` with rows of degree `a` for `e` and columns of degree `b` for `f`,
as a linear map of row vectors. -/
private def blockMap (e : ι → A) (f : κ → A) (a b : A) (M : Matrix ι κ R) :
    ModuleCat.of R ({i // e i = a} → R) ⟶ ModuleCat.of R ({k // f k = b} → R) :=
  ModuleCat.ofHom (M.submatrix Subtype.val Subtype.val).vecMulLinear

private theorem blockMap_basisFun (e : ι → A) (f : κ → A) (a b : A) (M : Matrix ι κ R)
    (i : {i // e i = a}) :
    (blockMap e f a b M).hom (Pi.basisFun R _ i) =
      ∑ k : {k // f k = b}, M i k • Pi.basisFun R _ k := by
  classical
  ext k
  simp [blockMap, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]

private theorem blockMap_comp (e : ι → A) (f : κ → A) (g : ν → A) (a b c : A)
    (M : Matrix ι κ R) (N : Matrix κ ν R) (hM : ∀ i j, M i j ≠ 0 → e i = a → f j = b) :
    blockMap e f a b M ≫ blockMap f g b c N = blockMap e g a c (M * N) := by
  ext x : 2
  simp only [blockMap, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, vecMulLinear_apply, vecMul_vecMul,
    ← submatrix_mul_of_injective M N (Subtype.val : {i // e i = a} → ι)
      (Subtype.val : {j // f j = b} → κ) (Subtype.val : {k // g k = c} → ν)
      Subtype.val_injective fun i j h ↦ ⟨⟨j, hM i j h i.property⟩, rfl⟩]

private theorem blockMap_one [DecidableEq ι] (e : ι → A) (a : A) :
    blockMap e e a a (1 : Matrix ι ι R) = 𝟙 _ :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simp [blockMap, submatrix_one _ Subtype.val_injective]

omit [Fintype κ] in
private theorem blockMap_eq_zero (e : ι → A) (f : κ → A) (a b : A) {M : Matrix ι κ R}
    (hM : ∀ i k, M i k ≠ 0 → e i = a → f k ≠ b) : blockMap e f a b M = 0 := by
  ext x k
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h : M i k = 0
  · simp [h]
  · exact (hM i k h i.property k.property).elim

end Block

section Degree

/-- Casting integer degrees into an additive group with one keeps a matrix raising the degrees by
one raising them by one: this is the degree hypothesis of `TauCeti.gradedMatrixComplex` for the
degrees read in `B`, for instance modulo `n` in `ZMod n`. -/
theorem gradedMatrix_degree_intCast {R : Type*} [Zero R] {ι : Type*} {B : Type*}
    [AddGroupWithOne B] {e : ι → ℤ} {D : Matrix ι ι R} (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1)
    (i k : ι) (h : D i k ≠ 0) : (e k : B) = e i + 1 := by
  rw [hD i k h, Int.cast_add, Int.cast_one]

/-- Applying a map that fixes zero to the entries keeps a matrix raising the degrees by one raising
them by one: this is the degree hypothesis of `TauCeti.gradedMatrixComplex` after a change of
coefficients, for instance along a ring homomorphism. -/
theorem gradedMatrix_degree_map {R S : Type*} [Zero R] [Zero S] {ι : Type*} {B : Type*} [Add B]
    [One B] {e : ι → B} {D : Matrix ι ι R} (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1) {f : R → S}
    (hf : f 0 = 0) (i k : ι) (h : D.map f i k ≠ 0) : e k = e i + 1 :=
  hD i k fun h' ↦ h (by rw [Matrix.map_apply, h', hf])

/-- Applying a ring homomorphism to the entries of a square matrix squaring to zero gives a matrix
squaring to zero: this is the hypothesis `D * D = 0` of `TauCeti.gradedMatrixComplex` after a
change of coefficients. -/
theorem gradedMatrix_map_mul_map_eq_zero {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    {ι : Type*} [Fintype ι] {D : Matrix ι ι R} (hDD : D * D = 0) (f : R →+* S) :
    D.map f * D.map f = 0 := by
  rw [← Matrix.map_mul, hDD, Matrix.map_zero _ (map_zero f)]

/-- Applying a map that fixes zero to the entries keeps a matrix preserving the degrees preserving
them: this is the degree hypothesis of `TauCeti.gradedMatrixComplexHom` after a change of
coefficients, for instance along a ring homomorphism. -/
theorem gradedMatrix_hom_degree_map {R S : Type*} [Zero R] [Zero S] {ι κ : Type*} {B : Type*}
    {e : ι → B} {e' : κ → B} {Φ : Matrix ι κ R} (hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i)
    {f : R → S} (hf : f 0 = 0) (i : ι) (k : κ) (h : Φ.map f i k ≠ 0) : e' k = e i :=
  hΦ i k fun h' ↦ h (by rw [Matrix.map_apply, h', hf])

/-- Applying a ring homomorphism to the entries of matrices `D`, `Φ`, `D'` with `D * Φ = Φ * D'`
keeps this relation: this is the chain map hypothesis of `TauCeti.gradedMatrixComplexHom` after a
change of coefficients. -/
theorem gradedMatrix_map_mul_map_eq_map_mul_map {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] {ι κ : Type*} [Fintype ι] [Fintype κ] {D : Matrix ι ι R}
    {Φ : Matrix ι κ R} {D' : Matrix κ κ R} (hΦD : D * Φ = Φ * D') (f : R →+* S) :
    D.map f * Φ.map f = Φ.map f * D'.map f := by
  rw [← Matrix.map_mul, hΦD, Matrix.map_mul]

/-- Transposing a matrix that changes the parities of the generators keeps it changing them, since
`-1 = 1` modulo `2`: this is the degree hypothesis of `TauCeti.gradedMatrixComplex` for the dual
complex. -/
theorem gradedMatrix_degree_transpose {R : Type*} [Zero R] {ι : Type*} {e : ι → ZMod 2}
    {D : Matrix ι ι R} (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1) (i k : ι) (h : Dᵀ i k ≠ 0) :
    e k = e i + 1 := by
  rw [transpose_apply] at h
  rw [hD k i h, CharTwo.add_cancel_right]

/-- **A matrix changing a parity that all the generators share vanishes.** Let `D` raise degrees by
`c`, from generators graded by `e` to generators graded by `e'`. If an additive map `χ` takes one
value on all these degrees and does not kill `c`, then `D = 0`. For instance, when all the
generators have degrees of one parity, every matrix of odd degree vanishes, `χ` being the
reduction modulo `2`: such a differential, and such a homotopy of degree `-1`, are zero. -/
theorem gradedMatrix_eq_zero_of_map_eq {R : Type*} [Zero R] {ι κ A B : Type*} [AddZeroClass A]
    [AddLeftCancelMonoid B] {e : ι → A} {e' : κ → A} {c : A} {D : Matrix ι κ R}
    (hD : ∀ i k, D i k ≠ 0 → e' k = e i + c) (χ : A →+ B) (hχ : χ c ≠ 0)
    (he : ∀ i k, χ (e' k) = χ (e i)) : D = 0 := by
  ext i k
  by_contra h
  have h' := congrArg χ (hD i k h)
  rw [map_add, he i k] at h'
  exact hχ (left_eq_add.1 h')

/-- **A matrix of odd degree between integer-graded generators of one parity vanishes**: the case
of `TauCeti.gradedMatrix_eq_zero_of_map_eq` for the reduction modulo `2`. -/
theorem gradedMatrix_eq_zero_of_odd_of_modEq {R : Type*} [Zero R] {ι κ : Type*} {e : ι → ℤ}
    {e' : κ → ℤ} {c : ℤ} {D : Matrix ι κ R} (hD : ∀ i k, D i k ≠ 0 → e' k = e i + c)
    (hc : Odd c) (he : ∀ i k, e' k ≡ e i [ZMOD 2]) : D = 0 :=
  gradedMatrix_eq_zero_of_map_eq hD (Int.castAddHom (ZMod 2))
    (by simpa [ZMod.intCast_eq_zero_iff_even] using hc) fun i k ↦ by
      simpa only [Int.coe_castAddHom] using (ZMod.intCast_eq_intCast_iff _ _ 2).2 (he i k)

/-- Rescaling the odd generators by `-1` negates a matrix `D` that changes the parities of the
generators: `-D i k = u i * D i k * (u k)⁻¹` for the unit `u i` equal to `1` on the even and to
`-1` on the odd generators. -/
theorem gradedMatrix_neg_apply_eq_mul_mul {R : Type*} [Ring R] {ι : Type*} {e : ι → ZMod 2}
    {D : Matrix ι ι R} (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1) (i k : ι) :
    (-D) i k = ↑(if e i = 0 then (1 : Rˣ) else -1) * D i k *
      ↑(if e k = 0 then (1 : Rˣ) else -1)⁻¹ := by
  by_cases h : D i k = 0
  · simp [h]
  · have hk := hD i k h
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 (e i) with hi | hi <;> simp [hi, hk, h11]

end Degree

section Complex

variable {R : Type u} [CommRing R] {A : Type*} [AddRightCancelSemigroup A] [One A]
  [DecidableEq A] {ι κ ν : Type v} [Fintype ι] [Fintype κ] [Fintype ν]

variable (e : ι → A) (D : Matrix ι ι R) (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1)
  (hDD : D * D = 0)

/-- The complex of free modules on the generators `ι` graded by `e`, with differential the matrix
`D` read by rows: its term of degree `a` is `R^{e⁻¹(a)}`, with the generators of degree `a` as
basis (`TauCeti.gradedMatrixComplexBasis`), and its differential sends the generator `i` to
`∑ₖ D i k • k` (`TauCeti.gradedMatrixComplex_d_basis`). -/
def gradedMatrixComplex : HomologicalComplex (ModuleCat.{max u v} R) (ComplexShape.up A) where
  X a := ModuleCat.of R ({i // e i = a} → R)
  d a b := blockMap e e a b D
  shape a b hab := blockMap_eq_zero e e a b fun i k h hi hk ↦
    hab (by rw [ComplexShape.up_Rel, ← hi, ← hk, hD i k h])
  d_comp_d' a b c hab _ := by
    rw [blockMap_comp e e e a b c D D fun i j h hi ↦ by rw [hD i j h, hi]; exact hab, hDD]
    exact blockMap_eq_zero e e a c fun i k h ↦ (h rfl).elim

/-- The basis of the term of degree `a` of `gradedMatrixComplex e D` given by the generators of
degree `a`. -/
def gradedMatrixComplexBasis (a : A) :
    Module.Basis {i // e i = a} R ((gradedMatrixComplex e D hD hDD).X a) :=
  Pi.basisFun R {i // e i = a}

variable {e D hD hDD}

/-- The differential of `gradedMatrixComplex e D` sends the generator `i` to `∑ₖ D i k • k`. -/
@[simp]
theorem gradedMatrixComplex_d_basis (a b : A) (i : {i // e i = a}) :
    ((gradedMatrixComplex e D hD hDD).d a b).hom (gradedMatrixComplexBasis e D hD hDD a i) =
      ∑ k : {k // e k = b}, D i k • gradedMatrixComplexBasis e D hD hDD b k :=
  blockMap_basisFun e e a b D i

/-- The differential of `gradedMatrixComplex e D` sends a vector `x` on the generators of degree
`a` to the vector `k ↦ ∑ᵢ x i * D i k` on the generators of degree `b`: by definition it is the
block of `D` acting on row vectors by `Matrix.vecMulLinear`. It is private because a public
statement cannot see that the terms of the complex are function types. -/
private theorem gradedMatrixComplex_d_apply (a b : A) (x : {i // e i = a} → R)
    (k : {k // e k = b}) :
    ((gradedMatrixComplex e D hD hDD).d a b).hom x k = ∑ i, x i * D i k :=
  rfl

/-- In the bases of generators, the matrix of the differential of `gradedMatrixComplex e D` from
degree `a` to degree `b` is the transpose of the block of `D` with rows of degree `a` and columns
of degree `b`. -/
@[simp]
theorem toMatrix_gradedMatrixComplex_d [DecidableEq ι] (a b : A) :
    LinearMap.toMatrix (gradedMatrixComplexBasis e D hD hDD a)
        (gradedMatrixComplexBasis e D hD hDD b) ((gradedMatrixComplex e D hD hDD).d a b).hom =
      (D.submatrix (Subtype.val : {i // e i = a} → ι) (Subtype.val : {k // e k = b} → ι))ᵀ := by
  ext k i
  rw [LinearMap.toMatrix_apply, gradedMatrixComplex_d_basis]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

/-- In the bases of generators reordered by `σ a`, the matrix of the differential of
`gradedMatrixComplex e D` from degree `a` to degree `b` has the entry `D i k` in the column of
the generator `i` and the row of the generator `k`. -/
theorem toMatrix_gradedMatrixComplex_d_reindex_apply {κ : A → Type*} [∀ a, Fintype (κ a)]
    [∀ a, DecidableEq (κ a)] (σ : ∀ a, {i // e i = a} ≃ κ a) (a b : A) (r : κ b)
    (s : κ a) :
    LinearMap.toMatrix ((gradedMatrixComplexBasis e D hD hDD a).reindex (σ a))
        ((gradedMatrixComplexBasis e D hD hDD b).reindex (σ b))
        ((gradedMatrixComplex e D hD hDD).d a b).hom r s =
      D ((σ a).symm s) ((σ b).symm r) := by
  classical
  rw [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
    gradedMatrixComplex_d_basis]
  simp [Finsupp.single_apply]

/-- **Rescaled generators.** If `D' i k = u i * D i k * (u k)⁻¹` for units `u i`, and the degrees
`e'` and `e` agree, then the differentials of `gradedMatrixComplex e' D'` in its bases of
generators have the matrices of the differentials of `gradedMatrixComplex e D` in its bases of
generators rescaled by `u`, both ordered by bijections `σ a`. -/
theorem toMatrix_gradedMatrixComplex_d_reindex_eq_unitsSMul {e' : ι → A} {D' : Matrix ι ι R}
    {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1} {hDD' : D' * D' = 0} (he : ∀ i, e' i = e i)
    (u : ι → Rˣ) (hu : ∀ i k, D' i k = u i * D i k * ↑(u k)⁻¹) {κ : A → Type*}
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] (σ : ∀ a, {i // e i = a} ≃ κ a) (a b : A) :
    LinearMap.toMatrix
        ((gradedMatrixComplexBasis e' D' hD' hDD' a).reindex
          ((Equiv.subtypeEquivRight fun i ↦ by rw [he i]).trans (σ a)))
        ((gradedMatrixComplexBasis e' D' hD' hDD' b).reindex
          ((Equiv.subtypeEquivRight fun i ↦ by rw [he i]).trans (σ b)))
        ((gradedMatrixComplex e' D' hD' hDD').d a b).hom =
      LinearMap.toMatrix
        (((gradedMatrixComplexBasis e D hD hDD a).reindex (σ a)).unitsSMul
          fun r ↦ u ((σ a).symm r))
        (((gradedMatrixComplexBasis e D hD hDD b).reindex (σ b)).unitsSMul
          fun r ↦ u ((σ b).symm r))
        ((gradedMatrixComplex e D hD hDD).d a b).hom := by
  ext r s
  rw [toMatrix_gradedMatrixComplex_d_reindex_apply (e := e') (κ := κ)
    fun a ↦ (Equiv.subtypeEquivRight fun i ↦ by rw [he i]).trans (σ a), LinearMap.toMatrix_apply]
  simp only [Basis.unitsSMul_apply, Basis.repr_unitsSMul, Units.smul_def, map_smul,
    smul_apply, smul_eq_mul]
  rw [← LinearMap.toMatrix_apply, toMatrix_gradedMatrixComplex_d_reindex_apply σ, hu]
  simp only [Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply_coe]
  ring

/-- **Relabelled generators.** Relabelling the generators along an equivalence `σ : μ ≃ ι` does
not change the matrices of the differentials, when the generators of `D.submatrix σ σ` are ordered
along `σ` as those of `D`. -/
theorem toMatrix_gradedMatrixComplex_d_reindex_submatrix {μ : Type*} [Fintype μ] (σ : μ ≃ ι)
    {hD' : ∀ i k, D.submatrix σ σ i k ≠ 0 → (e ∘ σ) k = (e ∘ σ) i + 1}
    {hDD' : D.submatrix σ σ * D.submatrix σ σ = 0} {κ : A → Type*} [∀ a, Fintype (κ a)]
    [∀ a, DecidableEq (κ a)] (τ : ∀ a, {i // e i = a} ≃ κ a) (a b : A) :
    LinearMap.toMatrix
        ((gradedMatrixComplexBasis (e ∘ σ) _ hD' hDD' a).reindex
          ((σ.subtypeEquiv fun _ ↦ Iff.rfl).trans (τ a)))
        ((gradedMatrixComplexBasis (e ∘ σ) _ hD' hDD' b).reindex
          ((σ.subtypeEquiv fun _ ↦ Iff.rfl).trans (τ b)))
        ((gradedMatrixComplex (e ∘ σ) _ hD' hDD').d a b).hom =
      LinearMap.toMatrix ((gradedMatrixComplexBasis e D hD hDD a).reindex (τ a))
        ((gradedMatrixComplexBasis e D hD hDD b).reindex (τ b))
        ((gradedMatrixComplex e D hD hDD).d a b).hom := by
  ext r s
  rw [toMatrix_gradedMatrixComplex_d_reindex_apply (e := e ∘ σ) (κ := κ)
      fun a ↦ (σ.subtypeEquiv fun _ ↦ Iff.rfl).trans (τ a),
    toMatrix_gradedMatrixComplex_d_reindex_apply]
  simp

/-- **Transposed generators.** For a ring homomorphism `h : R →+* R'`, the complex of the
transpose `(D.map h)ᵀ`, with the same degrees, is the dual of the complex of `D` read through `h`:
in the bases of generators ordered by bijections `σ a`, its differential from degree `a` to degree
`b` has the transpose of the image under `h` of the matrix of the differential of the complex of
`D` from degree `b` to degree `a`. -/
theorem toMatrix_gradedMatrixComplex_d_reindex_transpose_map {R' : Type*} [CommRing R']
    (h : R →+* R') {hD' : ∀ i k, (D.map h)ᵀ i k ≠ 0 → e k = e i + 1}
    {hDD' : (D.map h)ᵀ * (D.map h)ᵀ = 0} {κ : A → Type*} [∀ a, Fintype (κ a)]
    [∀ a, DecidableEq (κ a)] (σ : ∀ a, {i // e i = a} ≃ κ a) (a b : A) :
    LinearMap.toMatrix ((gradedMatrixComplexBasis e _ hD' hDD' a).reindex (σ a))
        ((gradedMatrixComplexBasis e _ hD' hDD' b).reindex (σ b))
        ((gradedMatrixComplex e (D.map h)ᵀ hD' hDD').d a b).hom =
      ((LinearMap.toMatrix ((gradedMatrixComplexBasis e D hD hDD b).reindex (σ b))
        ((gradedMatrixComplexBasis e D hD hDD a).reindex (σ a))
        ((gradedMatrixComplex e D hD hDD).d b a).hom).map h)ᵀ := by
  ext r s
  rw [transpose_apply, map_apply, toMatrix_gradedMatrixComplex_d_reindex_apply σ,
    toMatrix_gradedMatrixComplex_d_reindex_apply σ, transpose_apply, map_apply]

instance (a : A) : Module.Free R ((gradedMatrixComplex e D hD hDD).X a) :=
  Module.Free.of_basis (gradedMatrixComplexBasis e D hD hDD a)

instance (a : A) : Module.Finite R ((gradedMatrixComplex e D hD hDD).X a) :=
  Module.Finite.of_basis (gradedMatrixComplexBasis e D hD hDD a)

/-- The term of degree `a` of `gradedMatrixComplex e D` is free on the generators of degree
`a`. -/
theorem finrank_gradedMatrixComplex_X [Nontrivial R] (a : A) :
    finrank R ((gradedMatrixComplex e D hD hDD).X a) = Fintype.card {i // e i = a} :=
  Module.finrank_eq_card_basis (gradedMatrixComplexBasis e D hD hDD a)

/-- The complex of the zero matrix has zero differentials. -/
theorem gradedMatrixComplex_d_eq_zero (hD0 : D = 0) (a b : A) :
    (gradedMatrixComplex e D hD hDD).d a b = 0 := by
  subst hD0
  exact blockMap_eq_zero e e a b fun _ _ h ↦ (h rfl).elim

/-- Over a nontrivial ring, the homology of `gradedMatrixComplex e D` in degree `a` has rank at
most the number of generators of degree `a`. In particular it vanishes in a degree without
generators. -/
theorem finrank_homology_gradedMatrixComplex_le [Nontrivial R] (a : A) :
    finrank R ((gradedMatrixComplex e D hD hDD).homology a) ≤ Fintype.card {i // e i = a} := by
  rw [← finrank_gradedMatrixComplex_X (D := D) (hD := hD) (hDD := hDD)]
  exact HomologicalComplex.finrank_homology_le_finrank_X _ a

/-- Over a nontrivial ring, summed over a finite set `S` of degrees, the homology of
`gradedMatrixComplex e D` has total rank at most the number of generators with degree in `S`. -/
theorem sum_finrank_homology_gradedMatrixComplex_le [Nontrivial R] (S : Finset A) :
    ∑ a ∈ S, finrank R ((gradedMatrixComplex e D hD hDD).homology a) ≤
      (Finset.univ.filter fun i ↦ e i ∈ S).card := by
  calc ∑ a ∈ S, finrank R ((gradedMatrixComplex e D hD hDD).homology a)
      ≤ ∑ a ∈ S, Fintype.card {i // e i = a} :=
        Finset.sum_le_sum fun a _ ↦ finrank_homology_gradedMatrixComplex_le a
    _ = (Finset.univ.filter fun i ↦ e i ∈ S).card := by
        simp_rw [Fintype.card_subtype]
        exact Finset.sum_card_fiberwise_eq_card_filter _ _ _

/-- **The lacunary principle.** If no nonzero entry of `D` joins a generator of degree `a` to
another generator, the homology of `gradedMatrixComplex e D` in degree `a` is free of rank the
number of generators of degree `a`. This holds for instance if no two generators of consecutive
degrees have one of them in degree `a`. -/
theorem finrank_homology_gradedMatrixComplex_of_forall_ne [Nontrivial R] (a : A)
    (h : ∀ i k, D i k ≠ 0 → e i ≠ a ∧ e k ≠ a) :
    finrank R ((gradedMatrixComplex e D hD hDD).homology a) = Fintype.card {i // e i = a} := by
  have hd (b c : A) (hbc : b = a ∨ c = a) : (gradedMatrixComplex e D hD hDD).d b c = 0 :=
    blockMap_eq_zero e e b c fun i k hik hi ↦ by
      rcases hbc with rfl | rfl
      · exact ((h i k hik).1 hi).elim
      · exact (h i k hik).2
  rw [HomologicalComplex.finrank_homology_eq_finrank_X_of_d_eq_zero _ a (hd _ _ (.inr rfl))
    (hd _ _ (.inl rfl)), finrank_gradedMatrixComplex_X]

/-- **The homology of the complex of the zero matrix.** Over a nontrivial ring, the homology of
`gradedMatrixComplex e 0` in degree `a` is free of rank the number of generators of degree `a`. -/
theorem finrank_homology_gradedMatrixComplex_of_eq_zero [Nontrivial R] (hD0 : D = 0) (a : A) :
    finrank R ((gradedMatrixComplex e D hD hDD).homology a) = Fintype.card {i // e i = a} :=
  finrank_homology_gradedMatrixComplex_of_forall_ne a fun i k hik ↦ (hik (by simp [hD0])).elim

/-- Summed over a finite set `S` of degrees, the homology of the complex of the zero matrix has
total rank the number of generators with degree in `S`. -/
theorem sum_finrank_homology_gradedMatrixComplex_of_eq_zero [Nontrivial R] (hD0 : D = 0)
    (S : Finset A) :
    ∑ a ∈ S, finrank R ((gradedMatrixComplex e D hD hDD).homology a) =
      (Finset.univ.filter fun i ↦ e i ∈ S).card := by
  classical
  simp_rw [finrank_homology_gradedMatrixComplex_of_eq_zero hD0, Fintype.card_subtype]
  exact Finset.sum_card_fiberwise_eq_card_filter _ _ _

omit [Fintype κ] [Fintype ν] in
/-- A term of `gradedMatrixComplex e D` in a degree containing no generator is zero. -/
theorem isZero_gradedMatrixComplex_X {a : A} (ha : ∀ i, e i ≠ a) :
    Limits.IsZero ((gradedMatrixComplex e D hD hDD).X a) :=
  have : IsEmpty {i // e i = a} := ⟨fun i ↦ ha i i.property⟩
  have := (gradedMatrixComplexBasis e D hD hDD a).repr.toEquiv.subsingleton
  ModuleCat.isZero_of_subsingleton _

variable {e' : κ → A} {D' : Matrix κ κ R} {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1}
  {hDD' : D' * D' = 0} {e'' : ν → A} {D'' : Matrix ν ν R}
  {hD'' : ∀ i k, D'' i k ≠ 0 → e'' k = e'' i + 1} {hDD'' : D'' * D'' = 0}

/-- The chain map given by a degree-preserving matrix `Φ` commuting with the differentials,
`D * Φ = Φ * D'`, read by rows: it sends the generator `i` to `∑ₖ Φ i k • k`
(`TauCeti.gradedMatrixComplexHom_f_basis`). -/
def gradedMatrixComplexHom (Φ : Matrix ι κ R) (hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i)
    (hΦD : D * Φ = Φ * D') :
    gradedMatrixComplex e D hD hDD ⟶ gradedMatrixComplex e' D' hD' hDD' where
  f a := blockMap e e' a a Φ
  comm' a b hab := by
    -- The differentials and the chain maps of these complexes are blocks of matrices by
    -- definition.
    change blockMap e e' a a Φ ≫ blockMap e' e' a b D' = blockMap e e a b D ≫ blockMap e e' b b Φ
    rw [blockMap_comp e e' e' a a b Φ D' fun i j h hi ↦ by rw [hΦ i j h, hi],
      blockMap_comp e e e' a b b D Φ fun i j h hi ↦ by rw [hD i j h, hi]; exact hab, hΦD]

/-- The chain map of a matrix `Φ` sends the generator `i` to `∑ₖ Φ i k • k`. -/
@[simp]
theorem gradedMatrixComplexHom_f_basis {Φ : Matrix ι κ R} {hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i}
    {hΦD : D * Φ = Φ * D'} (a : A) (i : {i // e i = a}) :
    ((gradedMatrixComplexHom (hD' := hD') (hDD' := hDD') Φ hΦ hΦD).f a).hom
        (gradedMatrixComplexBasis e D hD hDD a i) =
      ∑ k : {k // e' k = a}, Φ i k • gradedMatrixComplexBasis e' D' hD' hDD' a k :=
  blockMap_basisFun e e' a a Φ i

/-- The chain map of a diagonal matrix `diagonal t` between two gradings `e` and `e'` of the same
generators that agree sends the generator `i` to `t i • i`. -/
theorem gradedMatrixComplexHom_diagonal_f_basis [DecidableEq ι] {e' : ι → A}
    {D' : Matrix ι ι R} {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1} {hDD' : D' * D' = 0}
    {t : ι → R} {hΦ : ∀ i k, diagonal t i k ≠ 0 → e' k = e i}
    {hΦD : D * diagonal t = diagonal t * D'} (he : ∀ i, e' i = e i) (a : A) (i : {i // e i = a}) :
    ((gradedMatrixComplexHom (hD' := hD') (hDD' := hDD') (diagonal t) hΦ hΦD).f a).hom
        (gradedMatrixComplexBasis e D hD hDD a i) =
      t i • gradedMatrixComplexBasis e' D' hD' hDD' a ⟨i, (he i).trans i.property⟩ := by
  rw [gradedMatrixComplexHom_f_basis, Finset.sum_eq_single ⟨i, (he i).trans i.property⟩]
  · rw [diagonal_apply_eq]
  · intro k _ hk
    rw [diagonal_apply_ne _ fun h ↦ hk (Subtype.ext h.symm), zero_smul]
  · simp

/-- The composite of the chain maps of two matrices is the chain map of their product. -/
theorem gradedMatrixComplexHom_comp {Φ : Matrix ι κ R} {Ψ : Matrix κ ν R}
    {hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i} {hΦD : D * Φ = Φ * D'}
    {hΨ : ∀ i k, Ψ i k ≠ 0 → e'' k = e' i} {hΨD : D' * Ψ = Ψ * D''} :
    gradedMatrixComplexHom (hD' := hD') (hDD' := hDD') Φ hΦ hΦD ≫
        gradedMatrixComplexHom (hD' := hD'') (hDD' := hDD'') Ψ hΨ hΨD =
      gradedMatrixComplexHom (hD := hD) (hDD := hDD) (Φ * Ψ) (eq_of_mul_apply_ne_zero hΦ hΨ)
        (mul_mul_eq_mul_mul_of_mul_eq_mul hΦD hΨD) := by
  refine HomologicalComplex.hom_ext _ _ fun a ↦ ?_
  exact blockMap_comp e e' e'' a a a Φ Ψ fun i j h hi ↦ by rw [hΦ i j h, hi]

/-- The identity matrix gives the identity chain map. -/
theorem gradedMatrixComplexHom_one [DecidableEq ι]
    {h₁ : ∀ i k, (1 : Matrix ι ι R) i k ≠ 0 → e k = e i} {h₁D : D * 1 = 1 * D} :
    gradedMatrixComplexHom (hD := hD) (hDD := hDD) (hD' := hD) (hDD' := hDD) 1 h₁ h₁D =
      𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun a ↦ ?_
  exact blockMap_one e a

section Desc

omit [Fintype κ] [Fintype ν]

variable {C C' : HomologicalComplex (ModuleCat.{max u v} R) (ComplexShape.up A)}
  (z : ∀ a, {i // e i = a} → C.X a)
  (hz : ∀ a a' i, (C.d a a').hom (z a i) = ∑ k : {k // e k = a'}, D i k • z a' k)

variable (D hD hDD) in
/-- **The map out of the complex of a graded matrix given by a family of elements.** Elements `z i`
of a complex `C`, one of degree `e i` for each generator `i`, whose differentials are given by the
rows of `D`, `d (z i) = ∑ₖ D i k • z k`, define a chain map from `gradedMatrixComplex e D` to `C`
sending the generator `i` to `z i` (`TauCeti.gradedMatrixComplexDesc_f_basis`). -/
def gradedMatrixComplexDesc : gradedMatrixComplex e D hD hDD ⟶ C where
  f a := ModuleCat.homEquiv.symm ((gradedMatrixComplexBasis e D hD hDD a).constr R (z a))
  comm' a a' _ := ModuleCat.hom_ext <| (gradedMatrixComplexBasis e D hD hDD a).ext fun i ↦ by
    simp [ModuleCat.homEquiv, Basis.constr_basis, hz, -Basis.constr_apply_fintype]

/-- The map `gradedMatrixComplexDesc` sends the generator `i` to the given element `z i`. -/
@[simp]
theorem gradedMatrixComplexDesc_f_basis (a : A) (i : {i // e i = a}) :
    ((gradedMatrixComplexDesc D hD hDD z hz).f a).hom (gradedMatrixComplexBasis e D hD hDD a i) =
      z a i := by
  simp [gradedMatrixComplexDesc, ModuleCat.homEquiv, Basis.constr_basis,
    -Basis.constr_apply_fintype]

/-- Two chain maps out of the complex of a graded matrix agree when they agree on the
generators. -/
theorem gradedMatrixComplex_hom_ext {φ ψ : gradedMatrixComplex e D hD hDD ⟶ C}
    (h : ∀ a i, (φ.f a).hom (gradedMatrixComplexBasis e D hD hDD a i) =
      (ψ.f a).hom (gradedMatrixComplexBasis e D hD hDD a i)) : φ = ψ :=
  HomologicalComplex.hom_ext _ _ fun a ↦ ModuleCat.hom_ext <|
    (gradedMatrixComplexBasis e D hD hDD a).ext (h a)

/-- The map given by a family of elements, followed by a chain map `φ`, is the map given by the
images of the elements under `φ`. -/
@[reassoc]
theorem gradedMatrixComplexDesc_comp (φ : C ⟶ C') :
    gradedMatrixComplexDesc D hD hDD z hz ≫ φ =
      gradedMatrixComplexDesc D hD hDD (fun a i ↦ (φ.f a).hom (z a i)) fun a a' i ↦ by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, φ.comm, ModuleCat.hom_comp,
          LinearMap.comp_apply, hz]
        simp :=
  gradedMatrixComplex_hom_ext fun a i ↦ by simp

end Desc

section OfBasis

omit [Fintype κ] [Fintype ν]

variable {C : HomologicalComplex (ModuleCat.{max u v} R) (ComplexShape.up A)}
  (b : ∀ a, Module.Basis {i // e i = a} R (C.X a))
  (hb : ∀ a a' i, (C.d a a').hom (b a i) = ∑ k : {k // e k = a'}, D i k • b a' k)

variable (e D hD hDD) in
/-- **Recognizing the complex of a graded matrix.** A complex whose term of each degree `a` has a
basis indexed by the generators of degree `a`, on which the differential is given by the rows of
`D`, is isomorphic to `gradedMatrixComplex e D`. The isomorphism matches the two bases
(`TauCeti.isoGradedMatrixComplexOfBasis_hom_f_basis`). -/
def isoGradedMatrixComplexOfBasis : C ≅ gradedMatrixComplex e D hD hDD :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a ↦ ((b a).equiv (gradedMatrixComplexBasis e D hD hDD a) (Equiv.refl _)).toModuleIso)
    (fun a a' _ ↦ ModuleCat.hom_ext <| (b a).ext fun i ↦ by
      simp [hb, Basis.equiv_apply])

/-- The isomorphism `isoGradedMatrixComplexOfBasis` sends each basis vector to the generator with
the same index. -/
@[simp]
theorem isoGradedMatrixComplexOfBasis_hom_f_basis (a : A) (i : {i // e i = a}) :
    ((isoGradedMatrixComplexOfBasis e D hD hDD b hb).hom.f a).hom (b a i) =
      gradedMatrixComplexBasis e D hD hDD a i := by
  simp [isoGradedMatrixComplexOfBasis, Basis.equiv_apply]

/-- The inverse of `isoGradedMatrixComplexOfBasis` sends each generator to the basis vector with
the same index. -/
@[simp]
theorem isoGradedMatrixComplexOfBasis_inv_f_basis (a : A) (i : {i // e i = a}) :
    ((isoGradedMatrixComplexOfBasis e D hD hDD b hb).inv.f a).hom
        (gradedMatrixComplexBasis e D hD hDD a i) = b a i := by
  simp [isoGradedMatrixComplexOfBasis, Basis.equiv_symm, Basis.equiv_apply]

end OfBasis

section OfEquiv

omit [Fintype ν]

variable (σ : ι ≃ κ) (he : ∀ i, e' (σ i) = e i) (hσD : D'.submatrix σ σ = D)

/-- **Relabelling the generators.** A bijection `σ` of the generators which preserves the degrees
and the entries of the matrices, `e' (σ i) = e i` and `D' (σ i) (σ k) = D i k`, gives an
isomorphism of the complexes of the graded matrices, sending each generator `i` to `σ i`
(`TauCeti.gradedMatrixComplexIsoOfEquiv_hom_f_basis`), with inverse sending `k` to `σ.symm k`
(`TauCeti.gradedMatrixComplexIsoOfEquiv_inv_f_basis`). -/
def gradedMatrixComplexIsoOfEquiv :
    gradedMatrixComplex e D hD hDD ≅ gradedMatrixComplex e' D' hD' hDD' :=
  let σ' (a : A) : {i // e i = a} ≃ {k // e' k = a} := σ.subtypeEquiv fun i ↦ by rw [he]
  (isoGradedMatrixComplexOfBasis e D hD hDD
    (fun a ↦ (gradedMatrixComplexBasis e' D' hD' hDD' a).reindex (σ' a).symm)
    fun a a' i ↦ by
      simp only [Basis.reindex_apply, Equiv.symm_symm, gradedMatrixComplex_d_basis]
      refine (Fintype.sum_equiv (σ' a') _ _ fun k ↦ ?_).symm
      rw [← hσD, submatrix_apply, Equiv.subtypeEquiv_apply, Equiv.subtypeEquiv_apply]).symm

/-- The isomorphism `TauCeti.gradedMatrixComplexIsoOfEquiv` sends each generator `i` to `σ i`. -/
@[simp]
theorem gradedMatrixComplexIsoOfEquiv_hom_f_basis (a : A) (i : {i // e i = a}) :
    ((gradedMatrixComplexIsoOfEquiv (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') σ he
        hσD).hom.f a).hom (gradedMatrixComplexBasis e D hD hDD a i) =
      gradedMatrixComplexBasis e' D' hD' hDD' a ⟨σ i, (he i).trans i.property⟩ := by
  rw [gradedMatrixComplexIsoOfEquiv, Iso.symm_hom, isoGradedMatrixComplexOfBasis_inv_f_basis,
    Basis.reindex_apply, Equiv.symm_symm, Equiv.subtypeEquiv_apply]

/-- The inverse of `TauCeti.gradedMatrixComplexIsoOfEquiv` sends each generator `k` to
`σ.symm k`. -/
@[simp]
theorem gradedMatrixComplexIsoOfEquiv_inv_f_basis (a : A) (k : {k // e' k = a}) :
    ((gradedMatrixComplexIsoOfEquiv (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') σ he
        hσD).inv.f a).hom (gradedMatrixComplexBasis e' D' hD' hDD' a k) =
      gradedMatrixComplexBasis e D hD hDD a
        ⟨σ.symm k, (he _).symm.trans ((congrArg e' (σ.apply_symm_apply k)).trans k.property)⟩ := by
  have hk : gradedMatrixComplexBasis e' D' hD' hDD' a k =
      ((gradedMatrixComplexIsoOfEquiv (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') σ he
        hσD).hom.f a).hom (gradedMatrixComplexBasis e D hD hDD a
          ⟨σ.symm k,
            (he _).symm.trans ((congrArg e' (σ.apply_symm_apply k)).trans k.property)⟩) := by
    rw [gradedMatrixComplexIsoOfEquiv_hom_f_basis]
    exact congrArg _ (Subtype.ext (σ.apply_symm_apply k).symm)
  rw [hk, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    Iso.hom_inv_id, HomologicalComplex.id_f]
  exact ModuleCat.id_apply _ _

/-- **Maps out of the relabelled complex**: relabelling the generators along `σ`, followed by the
map given by a family of elements `z'`, is the map given by the family `z' ∘ σ`. -/
@[reassoc]
theorem gradedMatrixComplexIsoOfEquiv_hom_comp_gradedMatrixComplexDesc
    {C : HomologicalComplex (ModuleCat.{max u v} R) (ComplexShape.up A)}
    {z : ∀ a, {i // e i = a} → C.X a}
    (hz : ∀ a a' i, (C.d a a').hom (z a i) = ∑ k : {k // e k = a'}, D i k • z a' k)
    {z' : ∀ a, {k // e' k = a} → C.X a}
    (hz' : ∀ a a' i, (C.d a a').hom (z' a i) = ∑ k : {k // e' k = a'}, D' i k • z' a' k)
    (h : ∀ a (i : {i // e i = a}), z' a ⟨σ i, (he i).trans i.property⟩ = z a i) :
    (gradedMatrixComplexIsoOfEquiv (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') σ he
        hσD).hom ≫ gradedMatrixComplexDesc D' hD' hDD' z' hz' =
      gradedMatrixComplexDesc D hD hDD z hz :=
  gradedMatrixComplex_hom_ext fun a i ↦ by simp [h]

end OfEquiv

end Complex

section Bounds

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] {e : ι → ℤ} {D : Matrix ι ι R}
  {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0}

/-- The complex of an integer-graded matrix vanishes below the least degree of its generators. -/
theorem isStrictlyGE_gradedMatrixComplex {a : ℤ} (ha : ∀ i, a ≤ e i) :
    CochainComplex.IsStrictlyGE (gradedMatrixComplex e D hD hDD) a :=
  (CochainComplex.isStrictlyGE_iff _ a).2 fun j hj ↦
    isZero_gradedMatrixComplex_X (e := e) (hD := hD) (hDD := hDD) (a := j) fun i h ↦ by
      have := ha i
      omega

/-- The complex of an integer-graded matrix vanishes above the largest degree of its
generators. -/
theorem isStrictlyLE_gradedMatrixComplex {b : ℤ} (hb : ∀ i, e i ≤ b) :
    CochainComplex.IsStrictlyLE (gradedMatrixComplex e D hD hDD) b :=
  (CochainComplex.isStrictlyLE_iff _ b).2 fun j hj ↦
    isZero_gradedMatrixComplex_X (e := e) (hD := hD) (hDD := hDD) (a := j) fun i h ↦ by
      have := hb i
      omega

end Bounds

section ExtendOfBasis

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]
  (emb : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ)) [emb.IsTruncLE]
  (ind : ι → ℕ) (D : Matrix ι ι R)
  (hD : ∀ i k, D i k ≠ 0 → emb.f (ind k) = emb.f (ind i) + 1) (hDD : D * D = 0)
  {C : ChainComplex (ModuleCat.{max u v} R) ℕ}
  (b : ∀ n, Module.Basis {i // ind i = n} R (C.X n))
  (hb : ∀ n i k, (b n).repr ((C.d (n + 1) n).hom (b (n + 1) i)) k = D i k)

/-- The generators of degree `emb n` are those of index `n`. -/
private def degreeEquiv (n : ℕ) : {i // emb.f (ind i) = emb.f n} ≃ {i // ind i = n} :=
  Equiv.subtypeEquivRight fun _ ↦ emb.injective_f.eq_iff

/-- The term of degree `n` of the restriction along `emb`, matched with the term of degree `n` of
`C` along the bases. -/
private def restrictionXIso (n : ℕ) :
    ((gradedMatrixComplex (fun i ↦ emb.f (ind i)) D hD hDD).restriction emb).X n ≅ C.X n :=
  ((gradedMatrixComplexBasis _ D hD hDD _).equiv (b n) (degreeEquiv emb ind n)).toModuleIso

private theorem restrictionXIso_hom_basis (n : ℕ) (i) :
    (restrictionXIso emb ind D hD hDD b n).hom.hom (gradedMatrixComplexBasis _ D hD hDD _ i) =
      b n (degreeEquiv emb ind n i) :=
  -- The morphism of `ModuleCat` underlying `LinearEquiv.toModuleIso` is the linear equivalence.
  Module.Basis.equiv_apply _ _ _ _

include hb in
/-- The restriction along `emb` is `C`. -/
private def restrictionIso :
    (gradedMatrixComplex (fun i ↦ emb.f (ind i)) D hD hDD).restriction emb ≅ C :=
  HomologicalComplex.Hom.isoOfComponents (restrictionXIso emb ind D hD hDD b) fun i j hij ↦ by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext <| (gradedMatrixComplexBasis _ D hD hDD _).ext fun i ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.restriction_d]
    rw [restrictionXIso_hom_basis, gradedMatrixComplex_d_basis, map_sum,
      ← (b j).sum_repr ((C.d _ j).hom _), ← (degreeEquiv emb ind j).sum_comp]
    simp_rw [hb, map_smul, restrictionXIso_hom_basis]
    -- `degreeEquiv` keeps the underlying generator, so the two sums agree term by term.
    rfl

include hb in
/-- The comparison of the restriction along `emb`, extended to `C.extend`. -/
private def toExtend :
    gradedMatrixComplex (fun i ↦ emb.f (ind i)) D hD hDD ⟶ C.extend emb :=
  emb.liftExtend (restrictionIso emb ind D hD hDD b hb).hom
    (ComplexShape.Embedding.hasLift_of_isTruncLE _ _)

/-- The morphism `toExtend` is an isomorphism: in degree `emb n` it is the comparison along the
bases, and off the image of `emb` both complexes vanish. -/
private theorem isIso_toExtend : IsIso (toExtend emb ind D hD hDD b hb) := by
  have (a : ℤ) : IsIso ((toExtend emb ind D hD hDD b hb).f a) := by
    by_cases ha : ∃ n, emb.f n = a
    · obtain ⟨n, rfl⟩ := ha
      exact (ComplexShape.Embedding.isIso_liftExtend_f_iff _ _ _ rfl).2 inferInstance
    · -- Off the image of `emb`, both terms vanish: every generator has a degree in the image.
      exact Limits.isIso_of_source_target_iso_zero _
        (isZero_gradedMatrixComplex_X fun i h ↦ ha ⟨ind i, h⟩).isoZero
        ((C.isZero_extend_X _ a fun n h ↦ ha ⟨n, h⟩)).isoZero
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Recognizing the complex of a graded matrix as an extension.** Let `emb` embed the chain
complexes indexed by `ℕ` into the cochain complexes indexed by `ℤ`, as `n ↦ -n` or `n ↦ p - n` do,
let `D` be a matrix on generators of degrees `emb (ind i)`, and `C` a chain complex indexed by `ℕ`
whose term of degree `n` has a basis indexed by the generators of index `n`, on which the
differential is given by the rows of `D`. Then the complex of `D` is `C` extended along `emb`. The
isomorphism matches the generators with the basis vectors
(`TauCeti.extendXIso_hom_gradedMatrixComplexIsoExtendOfBasis_hom_f_basis`,
`TauCeti.gradedMatrixComplexIsoExtendOfBasis_inv_f_extendXIso_inv_basis`). -/
def gradedMatrixComplexIsoExtendOfBasis :
    gradedMatrixComplex (fun i ↦ emb.f (ind i)) D hD hDD ≅ C.extend emb :=
  haveI := isIso_toExtend emb ind D hD hDD b hb
  asIso (toExtend emb ind D hD hDD b hb)

/-- The isomorphism `gradedMatrixComplexIsoExtendOfBasis` sends a generator `i` of index `n`, in
degree `j = emb n`, to the basis vector of `C` in degree `n` with index `i`. -/
@[simp]
theorem extendXIso_hom_gradedMatrixComplexIsoExtendOfBasis_hom_f_basis {n : ℕ} {j : ℤ}
    (hj : emb.f n = j) (i : {i // emb.f (ind i) = j}) :
    (C.extendXIso emb hj).hom.hom
        (((gradedMatrixComplexIsoExtendOfBasis emb ind D hD hDD b hb).hom.f j).hom
          (gradedMatrixComplexBasis _ D hD hDD j i)) =
      b n ⟨i, emb.injective_f (i.property.trans hj.symm)⟩ := by
  subst hj
  rw [gradedMatrixComplexIsoExtendOfBasis, asIso_hom, toExtend,
    ComplexShape.Embedding.liftExtend_f _ _ _ rfl]
  simp only [HomologicalComplex.restrictionXIso, restrictionIso, eqToIso_refl, Iso.refl_inv,
    ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply,
    HomologicalComplex.Hom.isoOfComponents_hom_f]
  exact restrictionXIso_hom_basis emb ind D hD hDD b n i

/-- The inverse of `gradedMatrixComplexIsoExtendOfBasis` sends the basis vector of `C` in degree `n`
with index `i` to the generator `i`, in degree `j = emb n`. -/
@[simp]
theorem gradedMatrixComplexIsoExtendOfBasis_inv_f_extendXIso_inv_basis {n : ℕ} {j : ℤ}
    (hj : emb.f n = j) (i : {i // emb.f (ind i) = j}) :
    ((gradedMatrixComplexIsoExtendOfBasis emb ind D hD hDD b hb).inv.f j).hom
        ((C.extendXIso emb hj).inv.hom
          (b n ⟨i, emb.injective_f (i.property.trans hj.symm)⟩)) =
      gradedMatrixComplexBasis _ D hD hDD j i := by
  rw [← extendXIso_hom_gradedMatrixComplexIsoExtendOfBasis_hom_f_basis emb ind D hD hDD b hb hj i,
    Iso.hom_inv_id_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
    HomologicalComplex.id_f, ModuleCat.id_apply]

end ExtendOfBasis

section Homotopy

variable {R : Type u} [CommRing R] {A : Type*} [AddGroup A] [One A] [DecidableEq A]
  {ι κ : Type v} [Fintype ι] [Fintype κ] {e : ι → A} {D : Matrix ι ι R}
  {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0} {e' : κ → A} {D' : Matrix κ κ R}
  {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1} {hDD' : D' * D' = 0}

/-- The components of the chain homotopy of a matrix `K`: its blocks, between the terms of the two
complexes. -/
private def homotopyBlock (K : Matrix ι κ R) (a b : A) :
    (gradedMatrixComplex e D hD hDD).X a ⟶ (gradedMatrixComplex e' D' hD' hDD').X b :=
  blockMap e e' a b K

/-- A matrix `K` lowering degrees by one with `Φ - Ψ = D * K + K * D'` is a chain homotopy between
the chain maps of `Φ` and `Ψ`. -/
def gradedMatrixComplexHomotopy {Φ Ψ : Matrix ι κ R} {hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i}
    {hΦD : D * Φ = Φ * D'} {hΨ : ∀ i k, Ψ i k ≠ 0 → e' k = e i} {hΨD : D * Ψ = Ψ * D'}
    (K : Matrix ι κ R) (hK : ∀ i k, K i k ≠ 0 → e' k + 1 = e i)
    (hΦΨ : Φ - Ψ = D * K + K * D') :
    Homotopy (gradedMatrixComplexHom (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') Φ hΦ hΦD)
      (gradedMatrixComplexHom Ψ hΨ hΨD) where
  hom := homotopyBlock K
  zero a b hab := blockMap_eq_zero e e' a b fun i k h hi hk ↦
    hab (by rw [ComplexShape.up_Rel, ← hi, ← hk, hK i k h])
  comm a := by
    rw [dNext_eq _ (show (ComplexShape.up A).Rel a (a + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up A).Rel (a - 1) a from sub_add_cancel a 1)]
    -- The differentials and the chain maps of these complexes are blocks of matrices by
    -- definition.
    change blockMap e e' a a Φ = blockMap e e a (a + 1) D ≫ blockMap e e' (a + 1) a K +
      blockMap e e' a (a - 1) K ≫ blockMap e' e' (a - 1) a D' + blockMap e e' a a Ψ
    rw [blockMap_comp e e e' a (a + 1) a D K fun i j h hi ↦ by rw [hD i j h, hi],
      blockMap_comp e e' e' a (a - 1) a K D' fun i j h hi ↦ by
        rw [← hi, ← hK i j h, add_sub_cancel_right]]
    ext x : 2
    simp only [blockMap, ModuleCat.hom_add, ModuleCat.hom_ofHom, LinearMap.add_apply,
      vecMulLinear_apply, ← vecMul_add]
    rw [sub_eq_iff_eq_add.mp hΦΨ]
    simp only [submatrix_add, Pi.add_apply]

/-- The chain homotopy of a matrix `K` sends the generator `i` of degree `a` to `∑ₖ K i k • k`,
over the generators `k` of degree `b`. -/
@[simp]
theorem gradedMatrixComplexHomotopy_hom_basis {Φ Ψ : Matrix ι κ R}
    {hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i} {hΦD : D * Φ = Φ * D'}
    {hΨ : ∀ i k, Ψ i k ≠ 0 → e' k = e i} {hΨD : D * Ψ = Ψ * D'} {K : Matrix ι κ R}
    {hK : ∀ i k, K i k ≠ 0 → e' k + 1 = e i} {hΦΨ : Φ - Ψ = D * K + K * D'} (a b : A)
    (i : {i // e i = a}) :
    ((gradedMatrixComplexHomotopy (hΦ := hΦ) (hΦD := hΦD) (hΨ := hΨ) (hΨD := hΨD) K hK
        hΦΨ).hom a b).hom (gradedMatrixComplexBasis e D hD hDD a i) =
      ∑ k : {k // e' k = b}, K i k • gradedMatrixComplexBasis e' D' hD' hDD' b k :=
  blockMap_basisFun e e' a b K i

/-- Matrices `Φ` and `Ψ` inverse to each other up to homotopies `K` and `K'`,
`Φ * Ψ - 1 = D * K + K * D` and `Ψ * Φ - 1 = D' * K' + K' * D'`, give a homotopy equivalence
between the complexes of `D` and `D'`. Its maps are the chain maps of `Φ` and `Ψ`
(`TauCeti.gradedMatrixComplexHomotopyEquiv_hom`, `TauCeti.gradedMatrixComplexHomotopyEquiv_inv`).
-/
def gradedMatrixComplexHomotopyEquiv [DecidableEq ι] [DecidableEq κ] (Φ : Matrix ι κ R)
    (Ψ : Matrix κ ι R) (hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i) (hΦD : D * Φ = Φ * D')
    (hΨ : ∀ i k, Ψ i k ≠ 0 → e k = e' i) (hΨD : D' * Ψ = Ψ * D) (K : Matrix ι ι R)
    (hK : ∀ i k, K i k ≠ 0 → e k + 1 = e i) (hΦΨ : Φ * Ψ - 1 = D * K + K * D)
    (K' : Matrix κ κ R) (hK' : ∀ i k, K' i k ≠ 0 → e' k + 1 = e' i)
    (hΨΦ : Ψ * Φ - 1 = D' * K' + K' * D') :
    HomotopyEquiv (gradedMatrixComplex e D hD hDD) (gradedMatrixComplex e' D' hD' hDD') where
  hom := gradedMatrixComplexHom Φ hΦ hΦD
  inv := gradedMatrixComplexHom Ψ hΨ hΨD
  homotopyHomInvId := by
    rw [gradedMatrixComplexHom_comp, ← gradedMatrixComplexHom_one (h₁ := eq_of_one_apply_ne_zero)
      (h₁D := by rw [Matrix.mul_one, Matrix.one_mul])]
    exact gradedMatrixComplexHomotopy K hK hΦΨ
  homotopyInvHomId := by
    rw [gradedMatrixComplexHom_comp, ← gradedMatrixComplexHom_one (h₁ := eq_of_one_apply_ne_zero)
      (h₁D := by rw [Matrix.mul_one, Matrix.one_mul])]
    exact gradedMatrixComplexHomotopy K' hK' hΨΦ

section HomotopyEquiv

variable [DecidableEq ι] [DecidableEq κ] {Φ : Matrix ι κ R} {Ψ : Matrix κ ι R}
  {hΦ : ∀ i k, Φ i k ≠ 0 → e' k = e i} {hΦD : D * Φ = Φ * D'} {hΨ : ∀ i k, Ψ i k ≠ 0 → e k = e' i}
  {hΨD : D' * Ψ = Ψ * D} {K : Matrix ι ι R} {hK : ∀ i k, K i k ≠ 0 → e k + 1 = e i}
  {hΦΨ : Φ * Ψ - 1 = D * K + K * D} {K' : Matrix κ κ R}
  {hK' : ∀ i k, K' i k ≠ 0 → e' k + 1 = e' i} {hΨΦ : Ψ * Φ - 1 = D' * K' + K' * D'}

/-- The forward map of the homotopy equivalence of `Φ` and `Ψ` is the chain map of `Φ`. -/
@[simp]
theorem gradedMatrixComplexHomotopyEquiv_hom :
    (gradedMatrixComplexHomotopyEquiv (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') Φ Ψ hΦ
        hΦD hΨ hΨD K hK hΦΨ K' hK' hΨΦ).hom =
      gradedMatrixComplexHom Φ hΦ hΦD :=
  (rfl)

/-- The backward map of the homotopy equivalence of `Φ` and `Ψ` is the chain map of `Ψ`. -/
@[simp]
theorem gradedMatrixComplexHomotopyEquiv_inv :
    (gradedMatrixComplexHomotopyEquiv (hD := hD) (hDD := hDD) (hD' := hD') (hDD' := hDD') Φ Ψ hΦ
        hΦD hΨ hΨD K hK hΦΨ K' hK' hΨΦ).inv =
      gradedMatrixComplexHom Ψ hΨ hΨD :=
  (rfl)

end HomotopyEquiv

end Homotopy

section Finrank

variable {k : Type u} [Field k] {A : Type*} [AddRightCancelSemigroup A] [One A] [DecidableEq A]
  {ι : Type v} [Fintype ι] {e : ι → A} {D : Matrix ι ι k}
  {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0}

/-- **The chain-rank inequality.** A complex homotopy equivalent to the complex of a graded matrix
over a field has, summed over any finite set of degrees, total homology of dimension at most the
number of generators. -/
theorem sum_finrank_homology_le_card_of_homotopyEquiv
    {C : HomologicalComplex (ModuleCat.{max u v} k) (ComplexShape.up A)}
    (E : HomotopyEquiv (gradedMatrixComplex e D hD hDD) C) (S : Finset A) :
    ∑ a ∈ S, finrank k (C.homology a) ≤ Fintype.card ι := by
  classical
  calc ∑ a ∈ S, finrank k (C.homology a)
      = ∑ a ∈ S, finrank k ((gradedMatrixComplex e D hD hDD).homology a) :=
        Finset.sum_congr rfl fun a _ ↦ (E.toHomologyIso a).toLinearEquiv.finrank_eq.symm
    _ ≤ (Finset.univ.filter fun i ↦ e i ∈ S).card := sum_finrank_homology_gradedMatrixComplex_le S
    _ ≤ Fintype.card ι := Finset.card_le_univ _

/-- **Homology of a graded matrix complex under a field extension.** For a homomorphism of fields
`φ : k →+* L`, the complex of the matrix `D.map φ`, which is the base change to `L` of
`M = gradedMatrixComplex e D`, has homology of the same dimension over `L` as `M` has over `k`, in
every degree. -/
theorem finrank_homology_gradedMatrixComplex_map {L : Type*} [Field L] (φ : k →+* L) (a : A) :
    finrank L ((gradedMatrixComplex e (D.map φ) (gradedMatrix_degree_map hD (map_zero φ))
      (gradedMatrix_map_mul_map_eq_zero hDD φ)).homology a) =
      finrank k ((gradedMatrixComplex e D hD hDD).homology a) := by
  classical
  refine HomologicalComplex.finrank_homology_eq_of_toMatrix_eq φ
    (c := gradedMatrixComplexBasis e D hD hDD) (e := gradedMatrixComplexBasis e (D.map φ) _ _)
    (fun b c _ ↦ ?_) a
  rw [toMatrix_gradedMatrixComplex_d, toMatrix_gradedMatrixComplex_d, Matrix.transpose_map,
    Matrix.submatrix_map]

/-- **The chain-rank inequality over a field extension.** Let `φ : k →+* L` be a homomorphism of
fields. If the complex of a graded matrix `δ` over `L` is homotopy equivalent to the complex of
`D.map φ`, the base change to `L` of `M = gradedMatrixComplex e D`, then `δ` has at least as many
generators as the total dimension over `k` of the homology of `M`, summed over any finite set of
degrees. -/
theorem sum_finrank_homology_le_card_of_homotopyEquiv_map {L : Type*} [Field L] (φ : k →+* L)
    {ι₁ : Type v} [Fintype ι₁] {e₁ : ι₁ → A} {δ : Matrix ι₁ ι₁ L}
    {hδ : ∀ i k, δ i k ≠ 0 → e₁ k = e₁ i + 1} {hδδ : δ * δ = 0}
    (E : HomotopyEquiv (gradedMatrixComplex e₁ δ hδ hδδ)
      (gradedMatrixComplex e (D.map φ) (gradedMatrix_degree_map hD (map_zero φ))
        (gradedMatrix_map_mul_map_eq_zero hDD φ)))
    (S : Finset A) :
    ∑ a ∈ S, finrank k ((gradedMatrixComplex e D hD hDD).homology a) ≤ Fintype.card ι₁ := by
  simp_rw [← finrank_homology_gradedMatrixComplex_map φ]
  exact sum_finrank_homology_le_card_of_homotopyEquiv E S

end Finrank

section Fold

variable {R : Type u} [CommRing R] {A B : Type*} [AddGroup A] [One A] [DecidableEq A]
  [AddGroup B] [One B] [DecidableEq B] {ι : Type v} [Fintype ι] {e : ι → A}
  {D : Matrix ι ι R} {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0}

/-- A complex of a graded matrix over an additive group of degrees is exact in degree `a` exactly
when every vector of degree `a` killed by the rows of `D` is a combination of the rows of the
generators of degree `a - 1`. -/
theorem gradedMatrixComplex_exactAt_iff (a : A) :
    (gradedMatrixComplex e D hD hDD).ExactAt a ↔
      ∀ x : {i // e i = a} → R, (∀ k : {k // e k = a + 1}, ∑ i, x i * D i k = 0) →
        ∃ y : {i // e i = a - 1} → R, ∀ k : {k // e k = a}, ∑ i, y i * D i k = x k := by
  rw [HomologicalComplex.exactAt_iff' _ (a - 1) a (a + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  have hd (b c : A) := gradedMatrixComplex_d_apply (hD := hD) (hDD := hDD) b c
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := h x (funext fun k ↦ (hd _ _ x k).trans (hx k))
    exact ⟨y, fun k ↦ (hd _ _ y k).symm.trans (congrFun hy k)⟩
  · intro h x hx
    obtain ⟨y, hy⟩ := h x fun k ↦ (hd _ _ x k).symm.trans (congrFun hx k)
    exact ⟨y, funext fun k ↦ (hd _ _ y k).trans (hy k)⟩

omit [One A] [One B] in
/-- A sum over the generators of degree `c = φ a` whose terms vanish off the generators of degree
`a` is the sum over the generators of degree `a`. -/
private theorem sum_eq_sum_subtype_of_map {M : Type*} [AddCommMonoid M] (φ : A →+ B) {a : A}
    {c : B} (hc : φ a = c) (f : {i // φ (e i) = c} → M)
    (hf : ∀ i : {i // φ (e i) = c}, e i ≠ a → f i = 0) :
    ∑ i, f i = ∑ i : {i // e i = a}, f ⟨i, by rw [i.property, hc]⟩ :=
  (Fintype.sum_of_injective
    (fun i : {i // e i = a} ↦ (⟨i, by rw [i.property, hc]⟩ : {i // φ (e i) = c}))
    (fun i j h ↦ Subtype.ext (congrArg Subtype.val h :)) _ _
    (fun i hi ↦ hf i fun h ↦ hi ⟨⟨i, h⟩, rfl⟩) fun _ ↦ rfl).symm

/-- **Folding the degrees of a graded matrix complex.** Let `φ : A →+ B` send `1` to `1`, and read
the degrees `e` of the generators through `φ`. The complex of the same matrix `D` with the degrees
`φ ∘ e` is exact in degree `b` exactly when the complex with the degrees `e` is exact in every
degree `a` over `b`: its term of degree `b` is the sum of the terms of the degrees `a` over `b`,
and its differential is the sum of their differentials. This applies for instance to degrees in
`ZMod n` read modulo a divisor of `n`. -/
theorem gradedMatrixComplex_exactAt_iff_forall_of_map {e' : ι → B}
    {hD' : ∀ i k, D i k ≠ 0 → e' k = e' i + 1} (φ : A →+ B) (hφ : φ 1 = 1)
    (he : ∀ i, e' i = φ (e i)) (b : B) :
    (gradedMatrixComplex e' D hD' hDD).ExactAt b ↔
      ∀ a, φ a = b → (gradedMatrixComplex e D hD hDD).ExactAt a := by
  obtain rfl : e' = fun i ↦ φ (e i) := funext he
  have hsub (a : A) : φ (a - 1) = φ a - 1 := by rw [map_sub, hφ]
  -- A nonzero entry `D i k` with `e k = a` forces `e i = a - 1`.
  have hpred {i k : ι} {a : A} (hk : e k = a) (hi : e i ≠ a - 1) : D i k = 0 :=
    by_contra fun h ↦ hi (by rw [eq_sub_iff_add_eq, ← hk, hD i k h])
  simp only [gradedMatrixComplex_exactAt_iff]
  constructor
  · rintro hP a rfl x hx
    -- Extend `x` by zero to the generators of degree `φ a`.
    obtain ⟨Y, hY⟩ := hP (fun i ↦ if h : e i = a then x ⟨i, h⟩ else 0) fun k ↦ by
      by_cases hk : e k = a + 1
      · rw [sum_eq_sum_subtype_of_map φ rfl _ fun i hi ↦ by
          rw [dite_eq_right_iff.2 fun h ↦ (hi h).elim, zero_mul], ← hx ⟨k, hk⟩]
        exact Fintype.sum_congr _ _ fun i ↦ by simp only [i.property, ↓reduceDIte]
      · refine Fintype.sum_eq_zero _ fun i ↦ ?_
        split_ifs with hi
        · exact mul_eq_zero_of_right _ (by_contra fun h ↦ hk (by rw [hD i k h, hi]))
        · exact zero_mul _
    refine ⟨fun i ↦ Y ⟨i, by rw [i.property, hsub]⟩, fun k ↦ ?_⟩
    have hk := hY ⟨k, by rw [k.property]⟩
    simp only [k.property, ↓reduceDIte] at hk
    rw [sum_eq_sum_subtype_of_map φ (hsub a) _
      fun i hi ↦ by rw [hpred k.property hi, mul_zero]] at hk
    exact hk
  · intro hQ X hX
    -- The part of `X` of each degree `a` over `b` is a cycle, hence a boundary.
    have h (a : A) (ha : φ a = b) := hQ a ha (fun i ↦ X ⟨i, by rw [i.property, ha]⟩) fun k ↦ by
      rw [← hX ⟨k, by rw [k.property, map_add, hφ, ha]⟩, sum_eq_sum_subtype_of_map φ ha _
        fun i hi ↦ by rw [hpred k.property (by rwa [add_sub_cancel_right]), mul_zero]]
    choose y hy using h
    have hy_congr {a a' : A} (h : a = a') (ha : φ a = b) (ha' : φ a' = b) (i : ι)
        (hi : e i = a - 1) (hi' : e i = a' - 1) : y a ha ⟨i, hi⟩ = y a' ha' ⟨i, hi'⟩ := by
      subst h
      rfl
    -- A generator `i` of degree `b - 1` lies in the part of degree `e i + 1` over `b`.
    have hb (i : {i // φ (e i) = b - 1}) : φ (e i + 1) = b := by
      rw [map_add, hφ, i.property, sub_add_cancel]
    refine ⟨fun i ↦ y (e i + 1) (hb i) ⟨i, (add_sub_cancel_right _ _).symm⟩, fun k ↦ ?_⟩
    rw [← hy (e k) k.property ⟨k, rfl⟩, sum_eq_sum_subtype_of_map φ (by rw [hsub, k.property]) _
      fun i hi ↦ by rw [hpred rfl hi, mul_zero]]
    exact Fintype.sum_congr _ _ fun i ↦
      congrArg (· * _) (hy_congr (eq_sub_iff_add_eq.1 i.property) _ k.property _ _ _)

/-- **Folding the degrees of a graded matrix complex**, acyclicity: reading the degrees of the
generators through `φ : A →+ B` sending `1` to `1` gives an acyclic complex exactly when the
complex with the original degrees is acyclic. -/
theorem gradedMatrixComplex_acyclic_iff_of_map {e' : ι → B}
    {hD' : ∀ i k, D i k ≠ 0 → e' k = e' i + 1} (φ : A →+ B) (hφ : φ 1 = 1)
    (he : ∀ i, e' i = φ (e i)) :
    (gradedMatrixComplex e' D hD' hDD).Acyclic ↔ (gradedMatrixComplex e D hD hDD).Acyclic := by
  rw [HomologicalComplex.acyclic_iff, HomologicalComplex.acyclic_iff]
  exact ⟨fun h a ↦ (gradedMatrixComplex_exactAt_iff_forall_of_map φ hφ he _).1 (h (φ a)) a rfl,
    fun h b ↦ (gradedMatrixComplex_exactAt_iff_forall_of_map φ hφ he b).2 fun a _ ↦ h a⟩

end Fold

section CancelPair

section Degree

variable {ι R A : Type*} [Ring R] [AddRightCancelSemigroup A] [One A] {e : ι → A}
  {D : Matrix ι ι R} {p q : ι}

/-- If `D` raises degrees by one, then so does the Schur complement of its entry `D p q`: this is
the degree hypothesis of `TauCeti.gradedMatrixComplex` for the cancelled matrix. -/
theorem gradedMatrix_degree_cancelPair (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1)
    (j l : {j // j ≠ p ∧ j ≠ q}) (h : D.cancelPair p q j l ≠ 0) : e l = e j + 1 := by
  by_cases hjl : D j l = 0
  · have : Nontrivial R := nontrivial_of_ne _ _ h
    rw [cancelPair_apply, hjl, zero_sub, neg_ne_zero] at h
    -- The entry is `-(D j q * a⁻¹ * D p l)`, so `D j q`, `a⁻¹` and `D p l` are all nonzero; in
    -- particular `a` is a unit, since `Ring.inverse` vanishes on the other elements.
    have hq := hD j q (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    have hl := hD p l (right_ne_zero_of_mul h)
    have ha : IsUnit (D p q) := by_contra fun ha ↦
      right_ne_zero_of_mul (left_ne_zero_of_mul h) (Ring.inverse_non_unit _ ha)
    rw [hl, add_right_cancel (hq.symm.trans (hD p q ha.ne_zero))]
  · exact hD j l hjl

/-- If `D` raises degrees by one and `D p q` is a unit, then the matrix comparing the Schur
complement of `D p q` with `D` preserves degrees: this is the degree hypothesis of
`TauCeti.gradedMatrixComplexHom` for the comparison. -/
theorem gradedMatrix_degree_cancelPairInclusion [DecidableEq ι]
    (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1) (ha : IsUnit (D p q)) (j : {j // j ≠ p ∧ j ≠ q})
    (k : ι) (h : D.cancelPairInclusion p q j k ≠ 0) : e k = e j := by
  by_cases hjk : (j : ι) = k
  · rw [hjk]
  · by_cases hk : k = p
    · subst hk
      have : Nontrivial R := nontrivial_of_ne _ _ h
      simp only [cancelPairInclusion_apply, hjk, ite_false, ite_true, zero_sub, neg_ne_zero] at h
      exact add_right_cancel ((hD k q ha.ne_zero).symm.trans (hD j q (left_ne_zero_of_mul h)))
    · simp [hjk, hk] at h

end Degree

variable {R : Type*} [CommRing R] {A : Type*} [AddRightCancelSemigroup A] [One A]
  [DecidableEq A] {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → A} {D : Matrix ι ι R}
  {p q : ι}

/-- **The comparison chain map of a cancellation.** If `D * D = 0` raises degrees by one and the
entry `D p q` is a unit, the chain map from the complex of the Schur complement of `D p q` to the
complex of `D` sending each remaining generator `j` to `j - D j q a⁻¹ p`. -/
def gradedMatrixComplexCancelPairHom (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1) (hDD : D * D = 0)
    (ha : IsUnit (D p q)) :
    gradedMatrixComplex (e ∘ Subtype.val) (D.cancelPair p q) (gradedMatrix_degree_cancelPair hD)
        (cancelPair_mul_self_eq_zero hDD ha) ⟶
      gradedMatrixComplex e D hD hDD :=
  gradedMatrixComplexHom (D.cancelPairInclusion p q) (gradedMatrix_degree_cancelPairInclusion hD ha)
    (cancelPair_mul_cancelPairInclusion hDD ha)

/-- The comparison chain map of a cancellation sends a remaining generator `j` to
`∑ₖ Φ j k • k`, where `Φ` is the comparison matrix `cancelPairInclusion D p q`. -/
@[simp]
theorem gradedMatrixComplexCancelPairHom_f_basis {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1}
    {hDD : D * D = 0} (ha : IsUnit (D p q)) (a : A) (j : {j : {j // j ≠ p ∧ j ≠ q} // e j = a}) :
    ((gradedMatrixComplexCancelPairHom hD hDD ha).f a).hom
        (gradedMatrixComplexBasis _ _ _ _ a j) =
      ∑ k : {k // e k = a},
        D.cancelPairInclusion p q j k • gradedMatrixComplexBasis e D hD hDD a k :=
  gradedMatrixComplexHom_f_basis a j

end CancelPair

end TauCeti
