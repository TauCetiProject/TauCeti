/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `dotProductBilin` and `dotProductEquiv` occur in the statement and the body below.
public import Mathlib.LinearAlgebra.Matrix.Dual
-- `BilinForm.IsSymm` occurs in the statement below.
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
-- `LinearMap.IsPerfPair` occurs in the statement below.
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
-- `StarOrderedRing` occurs in the statement below.
public import Mathlib.Algebra.Order.Star.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The dot product on `ι → R` is a perfect pairing

Mathlib's `dotProductEquiv` identifies `ι → R`, for `ι` finite, with its own dual under the dot
product. This file records the symmetry and perfectness of this pairing, so that the dot product
may be used directly as the pairing of a `RootPairing` or a `RootDatum` on `ι → R`.

Through the same identification, a linear equivalence `f : (ι → R) ≃ₗ[R] (κ → R)` has a
contragredient `f.dotProductContragredient`, the equivalence `g` with `g y ⬝ᵥ f x = y ⬝ᵥ x`. In
matrix terms it is the inverse transpose of `f`. It describes how a linear change of coordinates
acts on orthogonal complements for the dot product, for instance on the dual of a linear code.

For general bases, a linear map `g` whose matrix is the transpose of the matrix of `f` is the dual
map of `f` once the bases of the source and target of `g` are identified with the dual bases of
those of `f` (`LinearMap.toMatrix_eq_transpose_iff`). This is the converse reading of Mathlib's
`LinearMap.toMatrix_transpose`, and describes a based dual complex in coordinates.

## Main results

* `TauCeti.dotProductBilin_isPerfPair`: the dot product `dotProductBilin R R` on `ι → R` is a
  perfect pairing of that module with itself. It is not zero when `ι` is nonempty and `R` is
  nontrivial (`TauCeti.dotProductBilin_ne_zero`).
* `TauCeti.isSymm_dotProductBilin`: the standard dot-product bilinear form is symmetric.
  The instance `TauCeti.fact_isSymm_dotProductBilin` gives this fact as `Fact`.
* `TauCeti.isCompl_span_range_iInf_ker_dotProductBilin`: over a star-ordered field with trivial
  star, such as `ℝ`, the span of a family of vectors and its orthogonal space for the dot product
  are complementary. Hence every vector has the same dot products with the family as some vector in
  its span (`TauCeti.exists_mem_span_range_forall_dotProduct_eq`).
* `TauCeti.linearIndependent_of_dotProduct_diagonal`: a family whose dot products against a second
  family vanish off the diagonal and are right-regular on it is linearly independent.
* `Matrix.dotProductEquiv_transpose_mulVec`: dot-product duality turns multiplication by `Aᵀ`
  into the dual map of multiplication by a rectangular matrix `A`.
* `LinearEquiv.dotProductContragredient`: the contragredient of a linear equivalence for the dot
  product, characterized by `LinearEquiv.eq_dotProductContragredient_iff`, with matrix computed by
  `LinearEquiv.toMatrix'_dotProductContragredient`. Taking contragredients is involutive and
  compatible with composition and inversion. On invertible square matrices over a commutative
  ring it is `Matrix.GeneralLinearGroup.inverseTranspose`; here it acts on linear equivalences
  between possibly different coordinate spaces over a commutative semiring.
* `LinearMap.toMatrix_eq_transpose_iff`: a map whose matrix is the transpose of the matrix of `f`
  is the dual map of `f` under the identifications of the bases with dual bases.
-/

public section

namespace TauCeti

open _root_.Matrix

/-- Over a commutative semiring, the dot product on `ι → R` is a perfect pairing of that module
with itself: it is Mathlib's `dotProductEquiv` read as a bilinear map. -/
instance dotProductBilin_isPerfPair (R ι : Type*) [CommSemiring R] [Fintype ι] :
    (dotProductBilin R R : (ι → R) →ₗ[R] (ι → R) →ₗ[R] R).IsPerfPair := by
  classical
  have h : (dotProductBilin R R : (ι → R) →ₗ[R] (ι → R) →ₗ[R] R) =
      (dotProductEquiv R ι).toLinearMap := by
    ext x y
    simp
  rw [h]
  infer_instance

/-- Over a nontrivial commutative semiring, the dot product on `ι → R` is not the zero bilinear
map when `ι` is nonempty: it is a perfect pairing of a nontrivial module with itself. -/
theorem dotProductBilin_ne_zero {R ι : Type*} [CommSemiring R] [Nontrivial R] [Fintype ι]
    [Nonempty ι] : (dotProductBilin R R : (ι → R) →ₗ[R] (ι → R) →ₗ[R] R) ≠ 0 :=
  (dotProductBilin_isPerfPair R ι).nondegenerate.1.ne_zero

/-- The standard dot-product bilinear form is symmetric. -/
theorem isSymm_dotProductBilin {R ι : Type*} [CommSemiring R] [Fintype ι] :
    LinearMap.BilinForm.IsSymm
      (dotProductBilin R R : LinearMap.BilinForm R (ι → R)) := by
  constructor
  intro x y
  simpa only [RingHom.id_apply, dotProductBilin_apply_apply] using dotProduct_comm x y

/-- The symmetry of the dot product on `ι → R` as an instance, for constructions that take the
symmetry of a bilinear form as `Fact`. -/
instance fact_isSymm_dotProductBilin {R ι : Type*} [CommSemiring R] [Fintype ι] :
    Fact (LinearMap.BilinForm.IsSymm (dotProductBilin R R : LinearMap.BilinForm R (ι → R))) :=
  ⟨isSymm_dotProductBilin⟩

section StarOrderedField

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [TrivialStar R]
  {m n : Type*} [Fintype n]

/-- The span of a family `v` of vectors and the common kernel of the functionals
`x ↦ v i ⬝ᵥ x` are complementary over a star-ordered field with trivial star, such as `ℝ`. -/
theorem isCompl_span_range_iInf_ker_dotProductBilin (v : m → n → R) :
    IsCompl (Submodule.span R (Set.range v))
      (⨅ i, LinearMap.ker (dotProductBilin R R (v i))) := by
  have hker : ⨅ i, LinearMap.ker (dotProductBilin R R (v i)) =
      LinearMap.BilinForm.orthogonal (dotProductBilin R R) (Submodule.span R (Set.range v)) := by
    ext x
    simp only [Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.BilinForm.mem_orthogonal_span_range_iff]
  rw [hker, LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint isSymm_dotProductBilin.isRefl,
    Submodule.disjoint_def]
  intro x hx hx'
  have hself := LinearMap.BilinForm.mem_orthogonal_iff.1 hx' x hx
  rw [dotProductBilin_apply_apply] at hself
  exact dotProduct_star_self_eq_zero.1 (by rwa [star_trivial])

/-- Over a star-ordered field with trivial star, such as `ℝ`, every vector has the same dot product
with each member of a family `v` as some vector in the span of `v`. -/
theorem exists_mem_span_range_forall_dotProduct_eq (v : m → n → R) (x : n → R) :
    ∃ w ∈ Submodule.span R (Set.range v), ∀ i, v i ⬝ᵥ w = v i ⬝ᵥ x := by
  obtain ⟨w, hw, k, hk, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_span_range_iInf_ker_dotProductBilin v).sup_eq_top ▸ Submodule.mem_top (x := x))
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, dotProductBilin_apply_apply] at hk
  exact ⟨w, hw, fun i ↦ by rw [dotProduct_add, hk i, add_zero]⟩

end StarOrderedField

/-- **A family paired diagonally by a second family is linearly independent.** If `v i ⬝ᵥ w j`
vanishes whenever `i ≠ j` and right multiplication by `v i ⬝ᵥ w i` is injective, the `v i` are
linearly independent. If right multiplication by every nonzero element is injective
(`IsRightCancelMulZero R`, as over a ring without zero divisors or over `ℕ`), nonzero diagonal
entries suffice; in particular, this applies over `ℤ` with diagonal `2`. Absence of zero divisors
alone does not suffice over a semiring. The semiring may have zero divisors away from the chosen
diagonal entries.
The family index `κ` is arbitrary — neither finite nor decidable — and unrelated to the coordinate
index `ι`; the scalars need neither commute nor have additive inverses. -/
theorem linearIndependent_of_dotProduct_diagonal {κ ι R : Type*}
    [Fintype ι] [Semiring R] {v w : κ → ι → R} {c : κ → R}
    (hc : ∀ i, IsRightRegular (c i)) (hdiag : ∀ i, v i ⬝ᵥ w i = c i)
    (hoff : ∀ i j, i ≠ j → v i ⬝ᵥ w j = 0) :
    LinearIndependent R v := by
  rw [linearIndependent_iff'ₛ]
  intro s f g hfg j hj
  -- pairing a combination with `w j` kills every term but the `j`-th
  have hpair (f : κ → R) : (∑ i ∈ s, f i • v i) ⬝ᵥ w j = f j * c j := by
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem j hj fun i _ hij ↦ by rw [hoff i j hij, mul_zero], hdiag]
  exact hc j (by simpa only [hpair] using congrArg (· ⬝ᵥ w j) hfg)

end TauCeti

namespace Matrix

/-- Dot-product duality turns multiplication by `Aᵀ` into the dual map of multiplication by
`A`, for a rectangular matrix `A`. -/
theorem dotProductEquiv_transpose_mulVec {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommSemiring R] (A : Matrix m n R) (y : m → R) :
    dotProductEquiv R n (Aᵀ *ᵥ y) = (mulVecLin A).dualMap (dotProductEquiv R m y) := by
  refine LinearMap.ext fun z ↦ ?_
  simp only [dotProductEquiv_apply_apply, LinearMap.dualMap_apply, mulVecLin_apply]
  rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]

end Matrix

/-! ### The contragredient of a linear equivalence for the dot product -/

namespace LinearEquiv

open Matrix

variable {R ι κ μ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- The contragredient of a linear equivalence `f : (ι → R) ≃ₗ[R] (κ → R)` for the dot product:
the linear equivalence `g` with `g y ⬝ᵥ f x = y ⬝ᵥ x` for all `x` and `y`
(`LinearEquiv.eq_dotProductContragredient_iff`). It is the dual map of `f.symm`, read through the
identifications `dotProductEquiv` of `ι → R` and `κ → R` with their duals, and its matrix is the
transpose of the matrix of `f.symm` (`LinearEquiv.toMatrix'_dotProductContragredient`). -/
def dotProductContragredient (f : (ι → R) ≃ₗ[R] (κ → R)) : (ι → R) ≃ₗ[R] (κ → R) :=
  (dotProductEquiv R ι).trans (f.symm.dualMap.trans (dotProductEquiv R κ).symm)

/-- The contragredient of `f` is adjoint, for the dot product, to the inverse of `f`. -/
@[simp]
theorem dotProductContragredient_apply_dotProduct (f : (ι → R) ≃ₗ[R] (κ → R)) (y : ι → R)
    (x : κ → R) : f.dotProductContragredient y ⬝ᵥ x = y ⬝ᵥ f.symm x := by
  have h := congr($((dotProductEquiv R κ).apply_symm_apply
    (f.symm.dualMap (dotProductEquiv R ι y))) x)
  simpa only [dotProductContragredient, trans_apply, dotProductEquiv_apply_apply,
    dualMap_apply] using h

/-- A linear equivalence and its contragredient preserve the dot product jointly. -/
theorem dotProductContragredient_apply_dotProduct_apply (f : (ι → R) ≃ₗ[R] (κ → R))
    (y x : ι → R) : f.dotProductContragredient y ⬝ᵥ f x = y ⬝ᵥ x := by
  rw [dotProductContragredient_apply_dotProduct, symm_apply_apply]

/-- A linear equivalence and its contragredient preserve the dot product jointly, with the
contragredient applied on the right. -/
@[simp]
theorem apply_dotProduct_dotProductContragredient_apply (f : (ι → R) ≃ₗ[R] (κ → R))
    (x y : ι → R) : f x ⬝ᵥ f.dotProductContragredient y = x ⬝ᵥ y := by
  rw [dotProduct_comm, dotProductContragredient_apply_dotProduct_apply, dotProduct_comm]

/-- The contragredient of `f` is the unique linear equivalence `g` with `g y ⬝ᵥ f x = y ⬝ᵥ x`. -/
theorem eq_dotProductContragredient_iff {f g : (ι → R) ≃ₗ[R] (κ → R)} :
    g = f.dotProductContragredient ↔ ∀ y x, g y ⬝ᵥ f x = y ⬝ᵥ x := by
  refine ⟨by rintro rfl; simp, fun h ↦ ext fun y ↦ dotProduct_eq _ _ fun x ↦ ?_⟩
  rw [← f.apply_symm_apply x, h, dotProductContragredient_apply_dotProduct_apply]

/-- The matrix of the contragredient of `f` is the transpose of the matrix of `f.symm`. -/
@[simp]
theorem toMatrix'_dotProductContragredient (f : (ι → R) ≃ₗ[R] (κ → R)) :
    LinearMap.toMatrix' (f.dotProductContragredient : (ι → R) →ₗ[R] (κ → R)) =
      (LinearMap.toMatrix' (f.symm : (κ → R) →ₗ[R] (ι → R)))ᵀ := by
  ext j i
  rw [LinearMap.toMatrix'_apply, transpose_apply, LinearMap.toMatrix'_apply, coe_toLinearMap,
    coe_toLinearMap,
    ← dotProduct_single_one (f.dotProductContragredient (Pi.single i 1)) j,
    dotProductContragredient_apply_dotProduct, single_one_dotProduct]

/-- The contragredient of the identity is the identity. -/
@[simp]
theorem dotProductContragredient_refl :
    (refl R (ι → R)).dotProductContragredient = refl R (ι → R) :=
  (eq_dotProductContragredient_iff.2 fun _ _ ↦ rfl).symm

/-- Taking the contragredient is compatible with composition: the contragredient of `f.trans g`
is the composite of the contragredients of `f` and `g`. -/
@[simp]
theorem dotProductContragredient_trans (f : (ι → R) ≃ₗ[R] (κ → R)) (g : (κ → R) ≃ₗ[R] (μ → R)) :
    (f.trans g).dotProductContragredient =
      f.dotProductContragredient.trans g.dotProductContragredient :=
  (eq_dotProductContragredient_iff.2 fun _ _ ↦ by simp).symm

/-- Taking the contragredient is compatible with inversion: the contragredient of `f.symm` is
the inverse of the contragredient of `f`. -/
@[simp]
theorem dotProductContragredient_symm (f : (ι → R) ≃ₗ[R] (κ → R)) :
    f.symm.dotProductContragredient = f.dotProductContragredient.symm := by
  refine (eq_dotProductContragredient_iff.2 fun y x ↦ ?_).symm
  obtain ⟨z, rfl⟩ := f.dotProductContragredient.surjective y
  rw [symm_apply_apply, dotProductContragredient_apply_dotProduct]

/-- Taking the contragredient is an involution. -/
@[simp]
theorem dotProductContragredient_dotProductContragredient (f : (ι → R) ≃ₗ[R] (κ → R)) :
    f.dotProductContragredient.dotProductContragredient = f :=
  (eq_dotProductContragredient_iff.2 fun _ _ ↦
    apply_dotProduct_dotProductContragredient_apply ..).symm

end LinearEquiv

/-! ### Linear maps with transposed matrices -/

namespace LinearMap

open Matrix Module

variable {R ι ι' V V' W W' : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V']
  [AddCommMonoid W] [Module R W] [AddCommMonoid W'] [Module R W']

/-- **Maps with transposed matrices are dual maps.** The matrix of `g : W' → W` in bases `e'`,
`e` is the transpose of the matrix of `f : V → V'` in bases `c`, `c'` exactly when `g` is the
dual map of `f` under the identifications of `W` and `W'` with the duals of `V` and `V'` that
send `e` and `e'` to the dual bases of `c` and `c'`. This converts Mathlib's
`LinearMap.toMatrix_transpose` into a statement about any map with the transposed matrix. -/
theorem toMatrix_eq_transpose_iff (c : Basis ι R V) (c' : Basis ι' R V') (e : Basis ι R W)
    (e' : Basis ι' R W') {f : V →ₗ[R] V'} {g : W' →ₗ[R] W} :
    toMatrix e' e g = (toMatrix c c' f)ᵀ ↔
      (e.equiv c.dualBasis (Equiv.refl ι)).toLinearMap ∘ₗ g =
        f.dualMap ∘ₗ (e'.equiv c'.dualBasis (Equiv.refl ι')).toLinearMap := by
  have key (g : W' →ₗ[R] W) (h : toMatrix e' e g = (toMatrix c c' f)ᵀ) :
      (e.equiv c.dualBasis (Equiv.refl ι)).toLinearMap ∘ₗ g =
        f.dualMap ∘ₗ (e'.equiv c'.dualBasis (Equiv.refl ι')).toLinearMap :=
    e'.ext fun l ↦ c.ext fun k ↦ by
      have hkl := _root_.congr_fun₂ h k l
      rw [toMatrix_apply, transpose_apply, toMatrix_apply] at hkl
      conv_lhs => rw [comp_apply, LinearEquiv.coe_toLinearMap, ← e.sum_repr (g (e' l)), map_sum]
      simp [hkl, Finsupp.single_apply]
  refine ⟨key g, fun hg ↦ ?_⟩
  -- The map with the transposed matrix satisfies the same identity, so it is `g`.
  have h₀ := key _ (toMatrix_toLin e' e (toMatrix c c' f)ᵀ)
  rw [← h₀] at hg
  rw [← toMatrix_toLin e' e (toMatrix c c' f)ᵀ]
  exact congrArg (toMatrix e' e)
    (ext fun y ↦ (e.equiv c.dualBasis (Equiv.refl ι)).injective (LinearMap.congr_fun hg y))

end LinearMap
