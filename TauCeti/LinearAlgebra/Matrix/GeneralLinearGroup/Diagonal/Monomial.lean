/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The monomial subgroup of `GLₙ`

The *monomial subgroup* `TauCeti.monomialGL k n` of `GLₙ(k)` consists of the products
`GeneralLinearGroup.diagonal d * permutationGL σ` of a diagonal matrix of units and a permutation
matrix: the invertible
matrices with exactly one nonzero entry, a unit, in every row and column. It contains the diagonal
torus and always normalizes it (`TauCeti.monomialGL_le_normalizer`). When `kˣ` is nontrivial (and
`k` is commutative without zero divisors) it is the normalizer of the diagonal torus
(`TauCeti.normalizer_diagonalTorus_eq_monomialGL`), but over `𝔽₂` the diagonal torus is trivial
and its normalizer is all of `GLₙ(𝔽₂)`, while the monomial subgroup is the group of permutation
matrices.

Over a nontrivial semiring the factorization `g = GeneralLinearGroup.diagonal d * permutationGL σ`
is unique
(`TauCeti.diagGL_mul_permutationGL_injective`), so over a division semiring with `q` elements the
monomial subgroup has `n! (q - 1)ⁿ` elements (`TauCeti.natCard_monomialGL`) and contains the
diagonal torus with index `n!` (`TauCeti.relIndex_diagonalTorus_monomialGL`).

In rank two the diagonal torus is the split Cartan subgroup `C_s` of `GL₂(𝔽_q)` and the monomial
subgroup, the matrices that are diagonal or antidiagonal, is the subgroup `C_s⁺` stabilizing the
pair of coordinate lines. For `q > 2`, elements of the normalizer outside the torus have
trace zero (`TauCeti.trace_eq_zero_of_mem_normalizer_diagonalTorus`).
The two subgroups have indices `q(q + 1)` and `q(q + 1) / 2`
(`TauCeti.index_diagonalTorus_two`, `TauCeti.two_mul_index_monomialGL_two`), both contain `-1`,
and the determinant is surjective on both (`TauCeti.map_det_diagonalTorus`,
`TauCeti.map_det_monomialGL`).

## Main declarations

* `TauCeti.monomialGL k n`: the monomial subgroup, with `TauCeti.mem_monomialGL_iff` and the
  entrywise criterion `TauCeti.mem_monomialGL_iff_exists_perm`; in rank two,
  `TauCeti.mem_monomialGL_two_iff` says that a monomial matrix is diagonal or antidiagonal.
* `TauCeti.reindexGL_mem_monomialGL_iff`: the same criterion for a matrix with other indices that is
  reindexed by `Fin n`.
* `TauCeti.coe_permutationGL_mul_diagGL_apply`: the entries of a permutation matrix times a diagonal
  matrix, over any finite index type.
* `TauCeti.diagonalTorus_le_monomialGL`, `TauCeti.permutationGL_mem_monomialGL`,
  `TauCeti.monomialGL_le_normalizer`, `TauCeti.normalizer_diagonalTorus_eq_monomialGL`.
* `TauCeti.permutationMonomialGL`, `TauCeti.monomialGLQuotientMulEquivPerm`: permutation matrices
  as elements of the monomial subgroup, and the identification of the monomial subgroup modulo the
  diagonal torus with the symmetric group over a nontrivial semiring.
* `TauCeti.diagonalMonomialGL`: the diagonal matrices as elements of the monomial subgroup, with
  image the diagonal torus; in rank two, `TauCeti.torusMonomialGL` is its form on `kˣ × kˣ`.
* `TauCeti.wreathProductMulEquivMonomialGL`: wreath-product coordinates for the monomial subgroup.
* `TauCeti.natCard_monomialGL`, `TauCeti.relIndex_diagonalTorus_monomialGL`.
* `TauCeti.index_diagonalTorus_two`, `TauCeti.two_mul_index_monomialGL_two`,
  `TauCeti.neg_one_mem_monomialGL`,
  `TauCeti.map_det_monomialGL`.
* `TauCeti.transvectionUnit_notMem_monomialGL`, `TauCeti.monomialGL_ne_top`: a nontrivial
  transvection is not monomial, so the monomial subgroup is proper for `n ≥ 2`.
* `TauCeti.map_mem_monomialGL_iff`: being monomial is detected after an injective change of
  coefficients.

## References

* D. Zywina, *On the possible images of the mod `ℓ` representations associated to elliptic curves
  over `ℚ`*, arXiv:1508.07660, §1 (Notation) and §3.2.
-/

public section

open Matrix

namespace TauCeti

universe u

noncomputable section

variable {k : Type u} {n : ℕ}

section Semiring

variable [Semiring k]

variable (k n) in
/-- **The monomial subgroup** of `GLₙ(k)`: the products
`GeneralLinearGroup.diagonal d * permutationGL σ` of a diagonal
matrix of units and a permutation matrix. -/
def monomialGL : Subgroup (GL (Fin n) k) where
  carrier := {g | ∃ d : Fin n → kˣ, ∃ σ : Equiv.Perm (Fin n),
      g = GeneralLinearGroup.diagonal d * permutationGL σ}
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨d, σ, rfl⟩ ⟨d', σ', rfl⟩
    refine ⟨d * fun i ↦ d' (σ⁻¹ i), σ * σ', ?_⟩
    rw [map_mul, map_mul, ← permutationGL_mul_diagGL_mul_inv σ d']
    group
  inv_mem' := by
    rintro _ ⟨d, σ, rfl⟩
    refine ⟨(fun i ↦ d (σ i))⁻¹, σ⁻¹, ?_⟩
    rw [diagGL_mul_permutationGL, _root_.mul_inv_rev, ← map_inv, ← map_inv]

/-- Membership in the monomial subgroup. -/
theorem mem_monomialGL_iff {g : GL (Fin n) k} :
    g ∈ monomialGL k n ↔
      ∃ d : Fin n → kˣ, ∃ σ : Equiv.Perm (Fin n), g = GeneralLinearGroup.diagonal d *
          permutationGL σ :=
  Iff.rfl

/-- A diagonal matrix followed by a permutation matrix is monomial. -/
@[simp]
theorem diagGL_mul_permutationGL_mem_monomialGL (d : Fin n → kˣ) (σ : Equiv.Perm (Fin n)) :
    GeneralLinearGroup.diagonal d * permutationGL σ ∈ monomialGL k n :=
  ⟨d, σ, rfl⟩

/-- Diagonal matrices of units are monomial. -/
@[simp]
theorem diagGL_mem_monomialGL (d : Fin n → kˣ) : GeneralLinearGroup.diagonal d ∈ monomialGL k n :=
  ⟨d, 1, by simp⟩

/-- Permutation matrices are monomial. -/
@[simp]
theorem permutationGL_mem_monomialGL (σ : Equiv.Perm (Fin n)) :
    permutationGL σ ∈ monomialGL k n :=
  ⟨1, σ, by simp⟩

/-- The diagonal torus is contained in the monomial subgroup. -/
theorem diagonalTorus_le_monomialGL : diagonalTorus k n ≤ monomialGL k n := fun _ hg ↦ by
  obtain ⟨d, rfl⟩ := mem_diagonalTorus_iff_exists_diagGL.1 hg
  exact diagGL_mem_monomialGL d

/-- The monomial subgroup normalizes the diagonal torus. -/
theorem monomialGL_le_normalizer :
    monomialGL k n ≤ Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k)) := by
  rintro _ ⟨d, σ, rfl⟩
  exact mul_mem (Subgroup.le_normalizer (mem_diagonalTorus_iff_exists_diagGL.2 ⟨d, rfl⟩))
    (permutationGL_mem_normalizer σ)

/-- The entries of a permutation matrix times a diagonal matrix: the only nonzero entry of the
`j`-th column of `permutationGL σ * GeneralLinearGroup.diagonal d` is `d j`, in row `σ j`. -/
theorem coe_permutationGL_mul_diagGL_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (d : ι → kˣ) (i j : ι) :
    ((permutationGL (k := k) σ * GeneralLinearGroup.diagonal d : GL ι k) : Matrix ι ι k) i j =
      if σ j = i then (d j : k) else 0 := by
  rw [permutationGL_mul_diagGL, coe_mul_permutationGL_apply, GeneralLinearGroup.coe_diagonal_apply,
    Matrix.diagonal_apply]
  aesop

/-- **The entrywise membership criterion**: an invertible matrix is monomial exactly when, for
some permutation `σ`, its `(i, j)` entry vanishes unless `i = σ j`. -/
theorem mem_monomialGL_iff_exists_perm {g : GL (Fin n) k} :
    g ∈ monomialGL k n ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≠ σ j → (g : Matrix (Fin n) (Fin n) k) i j = 0 := by
  constructor
  · rintro ⟨d, σ, rfl⟩
    exact ⟨σ, fun i j hij ↦ by simp [hij]⟩
  · rintro ⟨σ, hσ⟩
    refine exists_eq_diagGL_mul_permutationGL_of_forall_eq_of_ne_zero_of_ne_zero
      fun i j l hj hl ↦ σ.injective ?_
    rw [← not_ne_iff.1 (mt (hσ i j) hj), ← not_ne_iff.1 (mt (hσ i l) hl)]

/-- Reindexing of an invertible matrix along a bijection `ι ≃ Fin n` gives a monomial matrix exactly
when, for some permutation `σ` of `ι`, the `(i, j)` entry of the matrix vanishes unless
`i = σ j`. -/
theorem reindexGL_mem_monomialGL_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n)
    {g : GL ι k} :
    e.reindexGL k g ∈ monomialGL k n ↔
      ∃ σ : Equiv.Perm ι, ∀ i j, i ≠ σ j → (g : Matrix ι ι k) i j = 0 := by
  rw [mem_monomialGL_iff_exists_perm, e.permCongr.surjective.exists]
  refine exists_congr fun σ ↦ (e.forall₂_congr e fun {i j} ↦ ?_).symm
  simp

/-- An invertible `2 × 2` matrix is monomial exactly when it is diagonal or antidiagonal. -/
theorem mem_monomialGL_two_iff {g : GL (Fin 2) k} :
    g ∈ monomialGL k 2 ↔ (g 0 1 = 0 ∧ g 1 0 = 0) ∨ (g 0 0 = 0 ∧ g 1 1 = 0) := by
  rw [mem_monomialGL_iff_exists_perm]
  constructor
  · rintro ⟨σ, hσ⟩
    rcases σ.eq_one_or_swap_fin_two with rfl | rfl
    · exact Or.inl ⟨hσ 0 1 (by simp), hσ 1 0 (by simp)⟩
    · exact Or.inr ⟨hσ 0 0 (by simp), hσ 1 1 (by simp)⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h, h']⟩
    · exact ⟨Equiv.swap 0 1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h, h']⟩

private def monomialFactorsToGL :
    WreathProduct kˣ (Fin n) →* GL (Fin n) k :=
  SemidirectProduct.lift GeneralLinearGroup.diagonal permutationGL fun σ ↦ MonoidHom.ext fun d ↦ by
    simp [permutationGL_mul_diagGL, funext_iff, Equiv.Perm.smul_def]

private theorem monomialFactorsToGL_apply
    (g : WreathProduct kˣ (Fin n)) :
    monomialFactorsToGL g = GeneralLinearGroup.diagonal g.left * permutationGL g.right := by
  rw [monomialFactorsToGL, SemidirectProduct.lift_apply]

private def monomialFactorsToMonomial :
    WreathProduct kˣ (Fin n) →* monomialGL k n :=
  monomialFactorsToGL.codRestrict (monomialGL k n) fun g ↦ by
    rw [monomialFactorsToGL_apply]
    exact diagGL_mul_permutationGL_mem_monomialGL g.left g.right

private theorem monomialFactorsToMonomial_apply
    (g : WreathProduct kˣ (Fin n)) :
    monomialFactorsToMonomial g =
      ⟨GeneralLinearGroup.diagonal g.left * permutationGL g.right,
        diagGL_mul_permutationGL_mem_monomialGL g.left g.right⟩ :=
  Subtype.ext (monomialFactorsToGL_apply g)

private theorem bijective_diagGL_mul_permutationGL [Nontrivial k] :
    Function.Bijective (fun p : (Fin n → kˣ) × Equiv.Perm (Fin n) ↦
      (⟨GeneralLinearGroup.diagonal p.1 * permutationGL p.2,
        diagGL_mul_permutationGL_mem_monomialGL p.1 p.2⟩ : monomialGL k n)) :=
  ⟨fun _ _ h ↦ diagGL_mul_permutationGL_injective (congrArg Subtype.val h),
    fun ⟨_, d, σ, h⟩ ↦ ⟨(d, σ), Subtype.ext h.symm⟩⟩

/-- Over a nontrivial semiring, the wreath product of the units with the symmetric group
identifies with the monomial subgroup via diagonal and permutation matrices. -/
def wreathProductMulEquivMonomialGL [Nontrivial k] :
    WreathProduct kˣ (Fin n) ≃* monomialGL k n :=
  MulEquiv.ofBijective monomialFactorsToMonomial <| by
    convert (SemidirectProduct.equivProd.bijective_comp _).mpr
      (bijective_diagGL_mul_permutationGL (k := k) (n := n)) using 1
    funext g
    exact monomialFactorsToMonomial_apply g

/-- The monomial matrix of wreath-product coordinates `(d, σ)` is the diagonal matrix of `d`
times the permutation matrix of `σ`. -/
theorem wreathProductMulEquivMonomialGL_apply [Nontrivial k]
    (d : Fin n → kˣ) (σ : Equiv.Perm (Fin n)) :
    wreathProductMulEquivMonomialGL (⟨d, σ⟩ : WreathProduct kˣ (Fin n)) =
      ⟨GeneralLinearGroup.diagonal d * permutationGL σ,
        diagGL_mul_permutationGL_mem_monomialGL d σ⟩ :=
  monomialFactorsToMonomial_apply _

/-- The inverse equivalence recovers the diagonal and permutation factors. -/
@[simp]
theorem wreathProductMulEquivMonomialGL_symm_apply [Nontrivial k]
    (d : Fin n → kˣ) (σ : Equiv.Perm (Fin n)) :
    wreathProductMulEquivMonomialGL.symm
        ⟨GeneralLinearGroup.diagonal d * permutationGL σ,
          diagGL_mul_permutationGL_mem_monomialGL d σ⟩ =
      (⟨d, σ⟩ : WreathProduct kˣ (Fin n)) := by
  rw [← wreathProductMulEquivMonomialGL_apply, MulEquiv.symm_apply_apply]

end Semiring

section Quotient

variable (k n) [Semiring k]

/-- Diagonal matrices of units as elements of the monomial subgroup. -/
def diagonalMonomialGL : (Fin n → kˣ) →* monomialGL k n :=
  GeneralLinearGroup.diagonal.codRestrict _ diagGL_mem_monomialGL

/-- The underlying matrix of `diagonalMonomialGL k n d` is the diagonal matrix of `d`. -/
@[simp]
theorem coe_diagonalMonomialGL (d : Fin n → kˣ) :
    (diagonalMonomialGL k n d : GL (Fin n) k) = GeneralLinearGroup.diagonal d :=
  (rfl)

/-- The diagonal matrices of units embed in the monomial matrices. -/
theorem diagonalMonomialGL_injective : Function.Injective (diagonalMonomialGL k n) :=
  (MonoidHom.injective_codRestrict _ _ _).2 GeneralLinearGroup.diagonal_injective

/-- The image of `diagonalMonomialGL k n` is the diagonal torus. -/
theorem range_diagonalMonomialGL :
    (diagonalMonomialGL k n).range = (diagonalTorus k n).subgroupOf (monomialGL k n) := by
  ext g
  rw [Subgroup.mem_subgroupOf, mem_diagonalTorus_iff_exists_diagGL, MonoidHom.mem_range]
  exact exists_congr fun d ↦ by rw [Subtype.ext_iff, coe_diagonalMonomialGL]

/-- The diagonal torus `(a, d) ↦ diag(a, d)` of `GL₂(k)`, with values in the monomial matrices. -/
def torusMonomialGL : kˣ × kˣ →* monomialGL k 2 :=
  (diagonalMonomialGL k 2).comp <| MonoidHom.mk' (finTwoArrowEquiv kˣ).symm fun s t ↦ by
    ext i
    fin_cases i <;> simp

/-- The torus in rank two is the diagonal torus on the pairs of units. -/
theorem torusMonomialGL_apply (t : kˣ × kˣ) :
    torusMonomialGL k t = diagonalMonomialGL k 2 ![t.1, t.2] :=
  (rfl)

/-- The underlying matrix of `torusMonomialGL k (a, d)` is the diagonal matrix of `a` and `d`. -/
@[simp]
theorem coe_torusMonomialGL (t : kˣ × kˣ) :
    (torusMonomialGL k t : GL (Fin 2) k) = GeneralLinearGroup.diagonal ![t.1, t.2] := by
  rw [torusMonomialGL_apply, coe_diagonalMonomialGL]

private theorem coe_torusMonomialGL_eq_comp :
    ⇑(torusMonomialGL k) = diagonalMonomialGL k 2 ∘ (finTwoArrowEquiv kˣ).symm :=
  funext fun t ↦ by rw [torusMonomialGL_apply, Function.comp_apply, finTwoArrowEquiv_symm_apply]

/-- The diagonal torus embeds in the monomial matrices. -/
theorem torusMonomialGL_injective : Function.Injective (torusMonomialGL k) := by
  rw [coe_torusMonomialGL_eq_comp]
  exact (diagonalMonomialGL_injective k 2).comp (Equiv.injective _)

/-- The image of `kˣ × kˣ` in the monomial matrices is the subgroup of diagonal matrices. -/
theorem range_torusMonomialGL :
    (torusMonomialGL k).range = (diagonalTorus k 2).subgroupOf (monomialGL k 2) := by
  rw [← range_diagonalMonomialGL]
  apply SetLike.coe_injective
  rw [MonoidHom.coe_range, MonoidHom.coe_range, coe_torusMonomialGL_eq_comp,
    (Equiv.surjective _).range_comp]

/-- Permutation matrices as elements of the monomial subgroup. -/
def permutationMonomialGL : Equiv.Perm (Fin n) →* monomialGL k n :=
  (permutationGL (k := k)).codRestrict _ permutationGL_mem_monomialGL

/-- The underlying matrix of `permutationMonomialGL k n σ` is the permutation matrix of `σ`. -/
@[simp]
theorem coe_permutationMonomialGL (σ : Equiv.Perm (Fin n)) :
    (permutationMonomialGL k n σ : GL (Fin n) k) = permutationGL (k := k) σ :=
  (rfl)

/-- The base inclusion corresponds to a diagonal matrix. -/
@[simp]
theorem wreathProductMulEquivMonomialGL_inl [Nontrivial k] (d : Fin n → kˣ) :
    wreathProductMulEquivMonomialGL (SemidirectProduct.inl d) =
      diagonalMonomialGL k n d := by
  have h : SemidirectProduct.inl d = (⟨d, 1⟩ : WreathProduct kˣ (Fin n)) :=
    SemidirectProduct.ext (SemidirectProduct.left_inl _) (SemidirectProduct.right_inl _)
  rw [h, wreathProductMulEquivMonomialGL_apply]
  apply Subtype.ext
  simp

/-- The permutation inclusion corresponds to a permutation matrix. -/
@[simp]
theorem wreathProductMulEquivMonomialGL_inr [Nontrivial k] (σ : Equiv.Perm (Fin n)) :
    wreathProductMulEquivMonomialGL (SemidirectProduct.inr σ) =
      permutationMonomialGL k n σ := by
  have h : SemidirectProduct.inr σ = (⟨1, σ⟩ : WreathProduct kˣ (Fin n)) :=
    SemidirectProduct.ext (SemidirectProduct.left_inr _) (SemidirectProduct.right_inr _)
  rw [h, wreathProductMulEquivMonomialGL_apply]
  apply Subtype.ext
  simp

/-- The diagonal torus is normal in the monomial subgroup. -/
instance normal_diagonalTorus_subgroupOf_monomialGL :
    ((diagonalTorus k n).subgroupOf (monomialGL k n)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer monomialGL_le_normalizer

variable {k n} in
/-- A monomial matrix, the product of a diagonal matrix and the permutation matrix of `σ`, lies in
the class of that permutation matrix modulo the diagonal torus. -/
theorem mk_eq_mk_permutationMonomialGL_of_eq_diagGL_mul_permutationGL
    (g : monomialGL k n) {d : Fin n → kˣ} {σ : Equiv.Perm (Fin n)}
    (hg : (g : GL (Fin n) k) = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ) :
    (QuotientGroup.mk g : monomialGL k n ⧸ (diagonalTorus k n).subgroupOf (monomialGL k n)) =
      QuotientGroup.mk (permutationMonomialGL k n σ) := by
  rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_subgroupOf, Subgroup.coe_div,
    coe_permutationMonomialGL, hg, mul_div_cancel_right]
  exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩

/-- Over a nontrivial semiring, every class of the monomial subgroup modulo the diagonal torus is
represented by exactly one permutation matrix. -/
private theorem mk_permutationMonomialGL_bijective [Nontrivial k] :
    Function.Bijective ((QuotientGroup.mk'
      ((diagonalTorus k n).subgroupOf (monomialGL k n))).comp (permutationMonomialGL k n)) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun σ hσ ↦ ?_, fun q ↦ ?_⟩
  · rwa [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf, coe_permutationMonomialGL, permutationGL_mem_diagonalTorus_iff]
      at hσ
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨d, σ, hg⟩ := mem_monomialGL_iff.mp g.property
    refine ⟨σ, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      mk_eq_mk_permutationMonomialGL_of_eq_diagGL_mul_permutationGL g hg]

/-- **The monomial subgroup modulo the diagonal torus is the symmetric group**, over a nontrivial
semiring: a permutation corresponds to the class of its permutation matrix. No units other than
`1` are needed, unlike for `TauCeti.diagonalNormalizerQuotientMulEquivPerm`. -/
def monomialGLQuotientMulEquivPerm [Nontrivial k] :
    monomialGL k n ⧸ (diagonalTorus k n).subgroupOf (monomialGL k n) ≃* Equiv.Perm (Fin n) :=
  (MulEquiv.ofBijective _ (mk_permutationMonomialGL_bijective k n)).symm

/-- The inverse quotient equivalence sends a permutation to the class of its permutation
matrix. -/
@[simp]
theorem monomialGLQuotientMulEquivPerm_symm_apply [Nontrivial k] (σ : Equiv.Perm (Fin n)) :
    (monomialGLQuotientMulEquivPerm k n).symm σ =
      QuotientGroup.mk (permutationMonomialGL k n σ) := by
  rw [monomialGLQuotientMulEquivPerm, MulEquiv.symm_symm, MulEquiv.ofBijective_apply,
    MonoidHom.comp_apply, QuotientGroup.mk'_apply]

/-- The quotient equivalence sends the class of a permutation matrix to that permutation. -/
@[simp]
theorem monomialGLQuotientMulEquivPerm_mk_permutationMonomialGL [Nontrivial k]
    (σ : Equiv.Perm (Fin n)) :
    monomialGLQuotientMulEquivPerm k n (QuotientGroup.mk (permutationMonomialGL k n σ)) = σ := by
  rw [← monomialGLQuotientMulEquivPerm_symm_apply, MulEquiv.apply_symm_apply]

/-- The quotient equivalence sends the class of a monomial matrix, the product of a diagonal
matrix and the permutation matrix of `σ`, to the permutation `σ`. -/
theorem monomialGLQuotientMulEquivPerm_mk_eq_of_eq_diagGL_mul_permutationGL [Nontrivial k]
    (g : monomialGL k n) {d : Fin n → kˣ} {σ : Equiv.Perm (Fin n)}
    (hg : (g : GL (Fin n) k) = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ) :
    monomialGLQuotientMulEquivPerm k n (QuotientGroup.mk g) = σ := by
  rw [mk_eq_mk_permutationMonomialGL_of_eq_diagGL_mul_permutationGL g hg,
    monomialGLQuotientMulEquivPerm_mk_permutationMonomialGL]

end Quotient

section Normalizer

variable [CommSemiring k] [IsCancelMulZero k] [Nontrivial kˣ]

/-- **The normalizer of the diagonal torus is the monomial subgroup** when `kˣ` is nontrivial. Over
`𝔽₂` this fails for `n ≥ 2`: the diagonal torus is trivial. -/
theorem normalizer_diagonalTorus_eq_monomialGL :
    Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k)) = monomialGL k n := by
  ext g
  exact mem_normalizer_diagonalTorus_iff_exists

/-- When `kˣ` is nontrivial, a matrix normalizing the diagonal torus but outside it
has trace zero. This fails over `𝔽₂`, where the diagonal torus is trivial. -/
theorem trace_eq_zero_of_mem_normalizer_diagonalTorus {g : GL (Fin 2) k}
    (hg : g ∈ Subgroup.normalizer (diagonalTorus k 2 : Set (GL (Fin 2) k)))
    (hn : g ∉ diagonalTorus k 2) : trace (g : Matrix (Fin 2) (Fin 2) k) = 0 := by
  rw [normalizer_diagonalTorus_eq_monomialGL] at hg
  rw [mem_diagonalTorus_iff, isDiag_fin_two_iff] at hn
  obtain ⟨h₀, h₁⟩ := (mem_monomialGL_two_iff.mp hg).resolve_left hn
  rw [trace_fin_two, h₀, h₁, zero_add]

end Normalizer

section DivisionSemiring

variable (k n) [DivisionSemiring k]

/-- **The order of the monomial subgroup**: over a division semiring with `q` elements it has
`n! (q - 1)ⁿ` elements. -/
theorem natCard_monomialGL :
    Nat.card (monomialGL k n) = n.factorial * (Nat.card k - 1) ^ n := by
  rw [← Nat.card_congr (wreathProductMulEquivMonomialGL (k := k) (n := n)).toEquiv,
    WreathProduct.card, Nat.card_units, Nat.card_fin]
  exact mul_comm _ _

/-- **The index of the diagonal torus in the monomial subgroup** is `n!`, the number of
permutation matrices, over a finite division semiring. -/
theorem relIndex_diagonalTorus_monomialGL [Finite k] :
    (diagonalTorus k n).relIndex (monomialGL k n) = n.factorial := by
  have hq : 0 < (Nat.card k - 1) ^ n := pow_pos (Nat.sub_pos_of_lt Finite.one_lt_card) n
  have h := (diagonalTorus k n).relIndex_mul_card (monomialGL k n)
  rw [inf_of_le_left diagonalTorus_le_monomialGL, natCard_diagonalTorus, natCard_monomialGL] at h
  exact Nat.eq_of_mul_eq_mul_right hq h

end DivisionSemiring

section Field

variable (k) [Field k]

/-! ### Rank two: the split Cartan subgroups `C_s` and `C_s⁺` -/

/-- **The index of the split Cartan subgroup** `C_s` of `GL₂(𝔽_q)` is `q(q + 1)`. -/
theorem index_diagonalTorus_two [Finite k] :
    (diagonalTorus k 2).index = Nat.card k * (Nat.card k + 1) := by
  have hq : 0 < (Nat.card k - 1) ^ 2 := pow_pos (Nat.sub_pos_of_lt Finite.one_lt_card) 2
  have h := (diagonalTorus k 2).card_mul_index
  rw [natCard_diagonalTorus, natCard_GL_fin_two] at h
  exact Nat.eq_of_mul_eq_mul_left hq h

/-- **The index of the monomial subgroup** `C_s⁺` of `GL₂(𝔽_q)` is `q(q + 1) / 2`. -/
theorem two_mul_index_monomialGL_two [Finite k] :
    2 * (monomialGL k 2).index = Nat.card k * (Nat.card k + 1) := by
  rw [← index_diagonalTorus_two, ← Subgroup.relIndex_mul_index diagonalTorus_le_monomialGL,
    relIndex_diagonalTorus_monomialGL, Nat.factorial_two]

end Field

section Ring

variable [Ring k]

/-- `-1` lies in the monomial subgroup. -/
@[simp]
theorem neg_one_mem_monomialGL : (-1 : GL (Fin n) k) ∈ monomialGL k n :=
  diagonalTorus_le_monomialGL neg_one_mem_diagonalTorus

/-- A nontrivial transvection `1 + c Eᵢⱼ` is not monomial: its `i`-th row has the two nonzero
entries `1` and `c`. -/
theorem transvectionUnit_notMem_monomialGL {i j : Fin n} (hij : i ≠ j) {c : k} (hc : c ≠ 0) :
    transvectionUnit hij c ∉ monomialGL k n := by
  have : Nontrivial k := nontrivial_of_ne c 0 hc
  rw [mem_monomialGL_iff_exists_perm]
  rintro ⟨σ, hσ⟩
  have hi : i = σ i := by
    by_contra h
    simpa [coe_transvectionUnit_eq_one_add_single, Matrix.single_apply, hij.symm] using hσ i i h
  have hj : i = σ j := by
    by_contra h
    exact hc (by
      simpa [coe_transvectionUnit_eq_one_add_single, Matrix.single_apply, hij] using hσ i j h)
  exact hij (σ.injective (hi.symm.trans hj))

/-- The monomial subgroup of `GLₙ` over a nontrivial ring is proper for `n ≥ 2`. -/
theorem monomialGL_ne_top [Nontrivial k] (hn : 2 ≤ n) : monomialGL k n ≠ ⊤ := fun h ↦
  transvectionUnit_notMem_monomialGL (i := ⟨0, by lia⟩) (j := ⟨1, by lia⟩)
    (by simp [Fin.ext_iff]) (one_ne_zero (α := k)) (h ▸ Subgroup.mem_top _)

end Ring

section CommRing

variable [CommRing k]

/-- **Being monomial is detected after an injective change of coefficients**: a matrix in
`GLₙ(k)` is monomial exactly when its image in `GLₙ(S)` is, for an injective ring homomorphism
`k → S`. -/
theorem map_mem_monomialGL_iff {S : Type*} [CommRing S] {f : k →+* S}
    (hf : Function.Injective f) {g : GL (Fin n) k} :
    Matrix.GeneralLinearGroup.map f g ∈ monomialGL S n ↔ g ∈ monomialGL k n := by
  simp only [mem_monomialGL_iff_exists_perm, Matrix.GeneralLinearGroup.map_apply,
    map_eq_zero_iff f hf]

/-- **The determinant is surjective on the monomial subgroup** of `GLₙ` for `n ≥ 1`. -/
theorem map_det_monomialGL [NeZero n] :
    (monomialGL k n).map Matrix.GeneralLinearGroup.det = ⊤ :=
  eq_top_iff.2 ((map_det_diagonalTorus (k := k) (n := n)).ge.trans
    (Subgroup.map_mono diagonalTorus_le_monomialGL))

end CommRing

end

end TauCeti
