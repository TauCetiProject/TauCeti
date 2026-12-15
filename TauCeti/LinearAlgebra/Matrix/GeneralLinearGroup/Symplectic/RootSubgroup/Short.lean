/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Sum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

-- Supplies `GLSymplecticFin.reindexGL_transvectionUnit` for the symplectic-membership proofs.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Long

/-!
# Short-root one-parameter subgroups of the symplectic group

For an arbitrary commutative ring `R` (including the zero ring, with no nontriviality, rank, or
characteristic hypothesis) and `m : ℕ`, this file constructs the elementary one-parameter
subgroups belonging to the short roots `eᵢ - eⱼ`, `eᵢ + eⱼ`, and `-eᵢ - eⱼ` in `Fin (m + m)`
coordinates inside `TauCeti.GLSymplecticFin m R`, together with the paired homomorphisms defined
for arbitrary index pairs and the `ShortRootFamily` index.

The long-root one-parameter subgroups live in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Long`, the uniform index
for all five root families lives in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Index`, and the
scheme-level root-subgroup morphisms live in
`TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic`.

## Main declarations

* `TauCeti.GLSymplecticFin.differenceShortRootHom`, `positiveSumShortRootHom`, and
  `negativeSumShortRootHom`: the three families of short-root one-parameter subgroups.
* `TauCeti.GLSymplecticFin.differenceShortRootUnit`, `positiveSumShortRootUnit`, and
  `negativeSumShortRootUnit`: the corresponding symplectic short-root elements.
* `TauCeti.GLSymplecticFin.positiveSumPairedHom` and `negativeSumPairedHom`: the paired
  one-parameter subgroups for any index pair; off the diagonal, the sum short-root subgroups.
* `TauCeti.GLSymplecticFin.ShortRootFamily`: a uniform index for the three short-root families.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10(c), where `Sp₂ₙ` is introduced as the subgroup
  of `GL₂ₙ` preserving a nondegenerate alternating form.
-/

public section

open Matrix

namespace TauCeti.GLSymplecticFin

universe u v

variable {m : ℕ} {R : Type u} [CommRing R]

/-- The two indices of the first transvection defining `x_{eᵢ-eⱼ}` are distinct. -/
theorem differenceShortRoot_first_indices_ne {i j : Fin m} (hij : i ≠ j) :
    (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)) (Sum.inl i) ≠
      finSumFinEquiv (Sum.inl j) :=
  (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).injective.ne
    (Sum.inl_injective.ne hij)

/-- The two indices of the second transvection defining `x_{eᵢ-eⱼ}` are distinct. -/
theorem differenceShortRoot_second_indices_ne {i j : Fin m} (hij : i ≠ j) :
    (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)) (Sum.inr j) ≠
      finSumFinEquiv (Sum.inr i) :=
  (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).injective.ne
    (Sum.inr_injective.ne hij.symm)

/-- In sum coordinates, the two elementary matrices defining a difference-root element form a
block-diagonal pair of transvections, over any finite index type. -/
theorem coe_differenceShortRootTransvectionUnits {l : Type*} [Fintype l] [DecidableEq l]
    {i j : l} (hij : i ≠ j) (c : R) :
    ((transvectionUnit (Sum.inl_injective.ne hij) c *
        transvectionUnit (Sum.inr_injective.ne hij.symm) (-c) :
          GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      Matrix.fromBlocks (Matrix.transvection i j c) 0 0
        (Matrix.transvection j i (-c)) := by
  simp only [Units.val_mul, coe_transvectionUnit, Matrix.transvection, Matrix.mul_add,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.single_mul_single_of_ne _ _ _ _ Sum.inl_ne_inr]
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, ite_false, add_zero]

private theorem differenceShortRoot_mem {i j : Fin m} (hij : i ≠ j) (c : R) :
    transvectionUnit (differenceShortRoot_first_indices_ne hij) c *
        transvectionUnit (differenceShortRoot_second_indices_ne hij) (-c) ∈
      GLSymplecticFin m R := by
  rw [mem_iff_reindexGL, map_mul]
  have hfirst := reindexGL_transvectionUnit (R := R)
    (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) c
  have hsecond := reindexGL_transvectionUnit (R := R)
    (Sum.inr j) (Sum.inr i) (Sum.inr_injective.ne hij.symm) (-c)
  rw [hfirst, hsecond, GLSymplectic.mem_iff_mem_symplecticGroup]
  rw [coe_differenceShortRootTransvectionUnits hij c]
  apply SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr
  simpa [Matrix.transvection] using
    Matrix.transvection_mul_transvection_same j i hij.symm c (-c)

private theorem positiveSumShortRoot_mem {i j : Fin m} (c : R) :
    transvectionUnit (Fin.finSumFinEquiv_inl_ne_inr i j) c *
        transvectionUnit (Fin.finSumFinEquiv_inl_ne_inr j i) c ∈
      GLSymplecticFin m R := by
  rw [mem_iff_reindexGL, map_mul]
  have hfirst := reindexGL_transvectionUnit (R := R)
    (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr c
  have hsecond := reindexGL_transvectionUnit (R := R)
    (Sum.inl j) (Sum.inr i) Sum.inl_ne_inr c
  rw [hfirst, hsecond, GLSymplectic.mem_iff_mem_symplecticGroup]
  have hmatrix :
      ((transvectionUnit (Sum.inl_ne_inr : (Sum.inl i : Fin m ⊕ Fin m) ≠ Sum.inr j) c *
          transvectionUnit (Sum.inl_ne_inr : (Sum.inl j : Fin m ⊕ Fin m) ≠ Sum.inr i) c :
            GL (Fin m ⊕ Fin m) R) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
        Matrix.fromBlocks 1 (Matrix.single i j c + Matrix.single j i c) 0 1 := by
    simp only [Units.val_mul, coe_transvectionUnit, Matrix.transvection, Matrix.mul_add,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ Sum.inr_ne_inl]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.single, Matrix.fromBlocks, Matrix.one_apply, add_comm]
  rw [hmatrix]
  exact SymplecticGroup.fromBlocks_upper_mem_iff.mpr
    (by simp [Matrix.transpose_add, Matrix.transpose_single, add_comm])

private theorem negativeSumShortRoot_mem {i j : Fin m} (c : R) :
    transvectionUnit (Fin.finSumFinEquiv_inr_ne_inl i j) c *
        transvectionUnit (Fin.finSumFinEquiv_inr_ne_inl j i) c ∈
      GLSymplecticFin m R := by
  rw [mem_iff_reindexGL, map_mul]
  have hfirst := reindexGL_transvectionUnit (R := R)
    (Sum.inr i) (Sum.inl j) Sum.inr_ne_inl c
  have hsecond := reindexGL_transvectionUnit (R := R)
    (Sum.inr j) (Sum.inl i) Sum.inr_ne_inl c
  rw [hfirst, hsecond, GLSymplectic.mem_iff_mem_symplecticGroup]
  have hmatrix :
      ((transvectionUnit (Sum.inr_ne_inl : (Sum.inr i : Fin m ⊕ Fin m) ≠ Sum.inl j) c *
          transvectionUnit (Sum.inr_ne_inl : (Sum.inr j : Fin m ⊕ Fin m) ≠ Sum.inl i) c :
            GL (Fin m ⊕ Fin m) R) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
        Matrix.fromBlocks 1 0 (Matrix.single i j c + Matrix.single j i c) 1 := by
    simp only [Units.val_mul, coe_transvectionUnit, Matrix.transvection, Matrix.mul_add,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ Sum.inl_ne_inr]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.single, Matrix.fromBlocks, Matrix.one_apply, add_comm]
  rw [hmatrix]
  exact SymplecticGroup.fromBlocks_lower_mem_iff.mpr
    (by simp [Matrix.transpose_add, Matrix.transpose_single, add_comm])

/-- The one-parameter subgroup attached to the short root `eᵢ-eⱼ`. -/
def differenceShortRootHom {i j : Fin m} (hij : i ≠ j) :
    Multiplicative R →* GLSymplecticFin m R :=
  MonoidHom.codRestrict
    (commutingTransvectionPairHom
      (differenceShortRoot_first_indices_ne hij)
      (differenceShortRoot_second_indices_ne hij)
      (Fin.finSumFinEquiv_inl_ne_inr j j) (Fin.finSumFinEquiv_inr_ne_inl i i)
      (invMonoidHom : Multiplicative R →* Multiplicative R))
    (GLSymplecticFin m R) (fun c ↦ by
      simpa only [commutingTransvectionPairHom_apply, invMonoidHom_apply, toAdd_inv] using
        differenceShortRoot_mem hij c.toAdd)

/-- The paired one-parameter subgroup
`c ↦ (1 + c E_{i,m+j})(1 + c E_{j,m+i})`.

When `i ≠ j`, this is the short-root subgroup for `eᵢ+eⱼ`; on the diagonal it is the
corresponding doubled long-root parametrization. -/
def positiveSumPairedHom (i j : Fin m) :
    Multiplicative R →* GLSymplecticFin m R :=
  MonoidHom.codRestrict
    (commutingTransvectionPairHom
      (Fin.finSumFinEquiv_inl_ne_inr i j) (Fin.finSumFinEquiv_inl_ne_inr j i)
      (Fin.finSumFinEquiv_inr_ne_inl j j) (Fin.finSumFinEquiv_inr_ne_inl i i)
      (MonoidHom.id _))
    (GLSymplecticFin m R) (fun c ↦ by
      simpa only [commutingTransvectionPairHom_apply, MonoidHom.id_apply] using
        positiveSumShortRoot_mem c.toAdd)

/-- The paired one-parameter subgroup
`c ↦ (1 + c E_{m+i,j})(1 + c E_{m+j,i})`.

When `i ≠ j`, this is the short-root subgroup for `-eᵢ-eⱼ`; on the diagonal it is the
corresponding doubled long-root parametrization. -/
def negativeSumPairedHom (i j : Fin m) :
    Multiplicative R →* GLSymplecticFin m R :=
  MonoidHom.codRestrict
    (commutingTransvectionPairHom
      (Fin.finSumFinEquiv_inr_ne_inl i j) (Fin.finSumFinEquiv_inr_ne_inl j i)
      (Fin.finSumFinEquiv_inl_ne_inr j j) (Fin.finSumFinEquiv_inl_ne_inr i i)
      (MonoidHom.id _))
    (GLSymplecticFin m R) (fun c ↦ by
      simpa only [commutingTransvectionPairHom_apply, MonoidHom.id_apply] using
        negativeSumShortRoot_mem c.toAdd)

/-- The one-parameter subgroup attached to the short root `eᵢ+eⱼ`. -/
def positiveSumShortRootHom {i j : Fin m} (_hij : i ≠ j) :
    Multiplicative R →* GLSymplecticFin m R :=
  positiveSumPairedHom i j

/-- The one-parameter subgroup attached to the short root `-eᵢ-eⱼ`. -/
def negativeSumShortRootHom {i j : Fin m} (_hij : i ≠ j) :
    Multiplicative R →* GLSymplecticFin m R :=
  negativeSumPairedHom i j

/-- The symplectic short-root element `x_{eᵢ-eⱼ}(c) = (1 + c E_{i,j})(1 - c E_{m+j,m+i})`. -/
def differenceShortRootUnit {i j : Fin m} (hij : i ≠ j) (c : R) :
    GLSymplecticFin m R :=
  differenceShortRootHom hij (Multiplicative.ofAdd c)

/-- The paired symplectic element
`(1 + c E_{i,m+j})(1 + c E_{j,m+i})`, which is `x_{eᵢ+eⱼ}(c)` when `i ≠ j`. -/
def positiveSumShortRootUnit {i j : Fin m} (hij : i ≠ j) (c : R) :
    GLSymplecticFin m R :=
  positiveSumShortRootHom hij (Multiplicative.ofAdd c)

/-- The paired symplectic element
`(1 + c E_{m+i,j})(1 + c E_{m+j,i})`, which is `x_{-eᵢ-eⱼ}(c)` when `i ≠ j`. -/
def negativeSumShortRootUnit {i j : Fin m} (hij : i ≠ j) (c : R) :
    GLSymplecticFin m R :=
  negativeSumShortRootHom hij (Multiplicative.ofAdd c)

/-- The difference short-root homomorphism evaluates to its paired transvection. -/
@[simp]
theorem differenceShortRootHom_apply {i j : Fin m} (hij : i ≠ j)
    (c : Multiplicative R) :
    differenceShortRootHom hij c =
      differenceShortRootUnit hij c.toAdd := by
  rw [differenceShortRootUnit, ofAdd_toAdd]

/-- The positive-sum short-root homomorphism evaluates to its paired transvection. -/
@[simp]
theorem positiveSumShortRootHom_apply {i j : Fin m} (hij : i ≠ j) (c : Multiplicative R) :
    positiveSumShortRootHom hij c =
      positiveSumShortRootUnit hij c.toAdd := by
  rw [positiveSumShortRootUnit, ofAdd_toAdd]

/-- The negative-sum short-root homomorphism evaluates to its paired transvection. -/
@[simp]
theorem negativeSumShortRootHom_apply {i j : Fin m} (hij : i ≠ j) (c : Multiplicative R) :
    negativeSumShortRootHom hij c =
      negativeSumShortRootUnit hij c.toAdd := by
  rw [negativeSumShortRootUnit, ofAdd_toAdd]

/-- The general-linear matrix underlying the paired element
`(1 + c E_{i,m+j})(1 + c E_{j,m+i})`, for an arbitrary index pair. -/
theorem coe_positiveSumPairedHom_apply (i j : Fin m) (c : Multiplicative R) :
    ((positiveSumPairedHom i j c : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      transvectionUnit (Fin.finSumFinEquiv_inl_ne_inr i j) c.toAdd *
        transvectionUnit (Fin.finSumFinEquiv_inl_ne_inr j i) c.toAdd := by
  simp [positiveSumPairedHom, commutingTransvectionPairHom_apply]

/-- The general-linear matrix underlying the paired element
`(1 + c E_{m+i,j})(1 + c E_{m+j,i})`, for an arbitrary index pair. -/
theorem coe_negativeSumPairedHom_apply (i j : Fin m) (c : Multiplicative R) :
    ((negativeSumPairedHom i j c : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      transvectionUnit (Fin.finSumFinEquiv_inr_ne_inl i j) c.toAdd *
        transvectionUnit (Fin.finSumFinEquiv_inr_ne_inl j i) c.toAdd := by
  simp [negativeSumPairedHom, commutingTransvectionPairHom_apply]

/-- Off the diagonal, the paired positive homomorphism is the positive-sum short-root element. -/
theorem positiveSumPairedHom_apply_of_ne {i j : Fin m} (hij : i ≠ j) (c : Multiplicative R) :
    positiveSumPairedHom i j c = positiveSumShortRootUnit hij c.toAdd :=
  positiveSumShortRootHom_apply hij c

/-- Off the diagonal, the paired negative homomorphism is the negative-sum short-root element. -/
theorem negativeSumPairedHom_apply_of_ne {i j : Fin m} (hij : i ≠ j) (c : Multiplicative R) :
    negativeSumPairedHom i j c = negativeSumShortRootUnit hij c.toAdd :=
  negativeSumShortRootHom_apply hij c

/-- The difference short-root element with parameter `0` is the identity. -/
@[simp]
theorem differenceShortRootUnit_zero {i j : Fin m} (hij : i ≠ j) :
    differenceShortRootUnit (R := R) hij 0 = 1 := by
  simpa only [differenceShortRootHom_apply, toAdd_one] using
    map_one (differenceShortRootHom (R := R) hij)

/-- Adding parameters multiplies difference short-root elements. -/
@[simp]
theorem differenceShortRootUnit_add {i j : Fin m} (hij : i ≠ j) (c d : R) :
    differenceShortRootUnit hij (c + d) =
      differenceShortRootUnit hij c * differenceShortRootUnit hij d := by
  simpa only [differenceShortRootHom_apply, toAdd_mul, toAdd_ofAdd] using
    map_mul (differenceShortRootHom hij) (Multiplicative.ofAdd c) (Multiplicative.ofAdd d)

/-- Negating the parameter of a difference short-root element inverts it. -/
@[simp]
theorem differenceShortRootUnit_neg {i j : Fin m} (hij : i ≠ j) (c : R) :
    differenceShortRootUnit hij (-c) = (differenceShortRootUnit hij c)⁻¹ := by
  simpa only [differenceShortRootHom_apply, toAdd_inv, toAdd_ofAdd] using
    map_inv (differenceShortRootHom hij) (Multiplicative.ofAdd c)

/-- The positive-sum short-root element with parameter `0` is the identity: the off-diagonal case
of `map_one` for `positiveSumPairedHom`. -/
@[simp]
theorem positiveSumShortRootUnit_zero {i j : Fin m} (hij : i ≠ j) :
    positiveSumShortRootUnit (R := R) hij 0 = 1 := by
  simpa only [positiveSumPairedHom_apply_of_ne hij, toAdd_one] using
    map_one (positiveSumPairedHom (R := R) i j)

/-- Adding parameters multiplies positive-sum short-root elements: the off-diagonal case of
`map_mul` for `positiveSumPairedHom`. -/
@[simp]
theorem positiveSumShortRootUnit_add {i j : Fin m} (hij : i ≠ j) (c d : R) :
    positiveSumShortRootUnit hij (c + d) =
      positiveSumShortRootUnit hij c * positiveSumShortRootUnit hij d := by
  simpa only [positiveSumPairedHom_apply_of_ne hij, toAdd_mul, toAdd_ofAdd] using
    map_mul (positiveSumPairedHom (R := R) i j) (Multiplicative.ofAdd c) (Multiplicative.ofAdd d)

/-- Negating the parameter of a positive-sum short-root element inverts it: the off-diagonal case
of `map_inv` for `positiveSumPairedHom`. -/
@[simp]
theorem positiveSumShortRootUnit_neg {i j : Fin m} (hij : i ≠ j) (c : R) :
    positiveSumShortRootUnit hij (-c) = (positiveSumShortRootUnit hij c)⁻¹ := by
  simpa only [positiveSumPairedHom_apply_of_ne hij, toAdd_inv, toAdd_ofAdd] using
    map_inv (positiveSumPairedHom (R := R) i j) (Multiplicative.ofAdd c)

/-- The negative-sum short-root element with parameter `0` is the identity: the off-diagonal case
of `map_one` for `negativeSumPairedHom`. -/
@[simp]
theorem negativeSumShortRootUnit_zero {i j : Fin m} (hij : i ≠ j) :
    negativeSumShortRootUnit (R := R) hij 0 = 1 := by
  simpa only [negativeSumPairedHom_apply_of_ne hij, toAdd_one] using
    map_one (negativeSumPairedHom (R := R) i j)

/-- Adding parameters multiplies negative-sum short-root elements: the off-diagonal case of
`map_mul` for `negativeSumPairedHom`. -/
@[simp]
theorem negativeSumShortRootUnit_add {i j : Fin m} (hij : i ≠ j) (c d : R) :
    negativeSumShortRootUnit hij (c + d) =
      negativeSumShortRootUnit hij c * negativeSumShortRootUnit hij d := by
  simpa only [negativeSumPairedHom_apply_of_ne hij, toAdd_mul, toAdd_ofAdd] using
    map_mul (negativeSumPairedHom (R := R) i j) (Multiplicative.ofAdd c) (Multiplicative.ofAdd d)

/-- Negating the parameter of a negative-sum short-root element inverts it: the off-diagonal case
of `map_inv` for `negativeSumPairedHom`. -/
@[simp]
theorem negativeSumShortRootUnit_neg {i j : Fin m} (hij : i ≠ j) (c : R) :
    negativeSumShortRootUnit hij (-c) = (negativeSumShortRootUnit hij c)⁻¹ := by
  simpa only [negativeSumPairedHom_apply_of_ne hij, toAdd_inv, toAdd_ofAdd] using
    map_inv (negativeSumPairedHom (R := R) i j) (Multiplicative.ofAdd c)

/-- **For a fixed parameter, the difference short-root element depends only on its index pair.**
Two proofs that the indices differ, and two spellings of the same indices, give the same element. -/
theorem differenceShortRootUnit_congr {i j i' j' : Fin m} (hij : i ≠ j) (hij' : i' ≠ j')
    (hi : i = i') (hj : j = j') (c : R) :
    differenceShortRootUnit hij c = differenceShortRootUnit hij' c := by
  subst hi
  subst hj
  rfl

/-- The general-linear matrix underlying `x_{eᵢ-eⱼ}(c)` is its two-transvection formula. Not
`@[simp]`: simp keeps short-root elements in the subgroup, using `differenceShortRootUnit_add` and
`differenceShortRootUnit_neg` there, and rewriting the coercion to the transvection product as well
would give two normal forms for the same matrix. -/
theorem coe_differenceShortRootUnit {i j : Fin m} (hij : i ≠ j) (c : R) :
    ((differenceShortRootUnit hij c : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      transvectionUnit (differenceShortRoot_first_indices_ne hij) c *
        transvectionUnit (differenceShortRoot_second_indices_ne hij) (-c) := by
  simp [differenceShortRootUnit, differenceShortRootHom,
    commutingTransvectionPairHom_apply]

/-- The matrix underlying `x_{eᵢ-eⱼ}(c)`, as the identity plus two matrix units. -/
-- Not `@[simp]`, for the same reason as `coe_differenceShortRootUnit`.
theorem coe_differenceShortRootUnit_eq_one_add_single_sub_single {i j : Fin m} (hij : i ≠ j)
    (c : R) :
    (((differenceShortRootUnit hij c : GLSymplecticFin m R) : GL (Fin (m + m)) R) :
        Matrix (Fin (m + m)) (Fin (m + m)) R) =
      1 + Matrix.single (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) c -
        Matrix.single (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inr i)) c := by
  -- The product of the two transvections of `coe_differenceShortRootUnit` has no cross term: the
  -- column of the first and the row of the second are an upper and a lower coordinate.
  have hzero : Matrix.single (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) c *
      Matrix.single (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inr i)) (-c) = 0 := by
    apply Matrix.single_mul_single_of_ne
    exact Fin.finSumFinEquiv_inl_ne_inr _ _
  rw [coe_differenceShortRootUnit, Units.val_mul, coe_transvectionUnit, coe_transvectionUnit,
    Matrix.transvection, Matrix.transvection, add_mul, one_mul, mul_add, mul_one, hzero,
    ← Matrix.single_neg]
  abel

/-- The general-linear matrix underlying `x_{eᵢ+eⱼ}(c)` is its two-transvection formula. Not
`@[simp]`, for the same reason as `coe_differenceShortRootUnit`. -/
theorem coe_positiveSumShortRootUnit {i j : Fin m} (hij : i ≠ j) (c : R) :
    ((positiveSumShortRootUnit hij c : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      transvectionUnit (Fin.finSumFinEquiv_inl_ne_inr i j) c *
        transvectionUnit (Fin.finSumFinEquiv_inl_ne_inr j i) c := by
  simpa only [positiveSumPairedHom_apply_of_ne hij, toAdd_ofAdd] using
    coe_positiveSumPairedHom_apply (R := R) i j (Multiplicative.ofAdd c)

/-- The general-linear matrix underlying `x_{-eᵢ-eⱼ}(c)` is its two-transvection formula. Not
`@[simp]`, for the same reason as `coe_differenceShortRootUnit`. -/
theorem coe_negativeSumShortRootUnit {i j : Fin m} (hij : i ≠ j) (c : R) :
    ((negativeSumShortRootUnit hij c : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      transvectionUnit (Fin.finSumFinEquiv_inr_ne_inl i j) c *
        transvectionUnit (Fin.finSumFinEquiv_inr_ne_inl j i) c := by
  simpa only [negativeSumPairedHom_apply_of_ne hij, toAdd_ofAdd] using
    coe_negativeSumPairedHom_apply (R := R) i j (Multiplicative.ofAdd c)

/-- The positive sum root adds two entries in opposite positions of one off-diagonal block. -/
theorem coe_positiveSumShortRootUnit_eq_one_add_single_add_single
    {i j : Fin m} (hij : i ≠ j) (c : R) :
    (((positiveSumShortRootUnit hij c : GLSymplecticFin m R) : GL (Fin (m + m)) R) :
        Matrix (Fin (m + m)) (Fin (m + m)) R) =
      1 + Matrix.single (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) c +
        Matrix.single (finSumFinEquiv (Sum.inl j)) (finSumFinEquiv (Sum.inr i)) c := by
  rw [coe_positiveSumShortRootUnit, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single, Matrix.one_add_single_mul_one_add_single_of_ne
      (Fin.finSumFinEquiv_inr_ne_inl j j)]

/-- The negative sum root adds two entries in opposite positions of one off-diagonal block. -/
theorem coe_negativeSumShortRootUnit_eq_one_add_single_add_single
    {i j : Fin m} (hij : i ≠ j) (c : R) :
    (((negativeSumShortRootUnit hij c : GLSymplecticFin m R) : GL (Fin (m + m)) R) :
        Matrix (Fin (m + m)) (Fin (m + m)) R) =
      1 + Matrix.single (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) c +
        Matrix.single (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inl i)) c := by
  rw [coe_negativeSumShortRootUnit, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single, Matrix.one_add_single_mul_one_add_single_of_ne
      (Fin.finSumFinEquiv_inl_ne_inr j j)]

-- Regression tests: sums and negations of parameters have one simp normal form in `GL`.
example {i j : Fin m} (hij : i ≠ j) (c d : R) :
    ((differenceShortRootUnit hij (c + d) : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
        differenceShortRootUnit hij c * differenceShortRootUnit hij d ∧
      ((differenceShortRootUnit hij (-c) : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
        (differenceShortRootUnit hij c : GL (Fin (m + m)) R)⁻¹ := by
  simp

example {i j : Fin m} (hij : i ≠ j) (c d : R) :
    ((positiveSumShortRootUnit hij (c + d) : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
        positiveSumShortRootUnit hij c * positiveSumShortRootUnit hij d ∧
      ((positiveSumShortRootUnit hij (-c) : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
        (positiveSumShortRootUnit hij c : GL (Fin (m + m)) R)⁻¹ := by
  simp

example {i j : Fin m} (hij : i ≠ j) (c d : R) :
    ((negativeSumShortRootUnit hij (c + d) : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
        negativeSumShortRootUnit hij c * negativeSumShortRootUnit hij d ∧
      ((negativeSumShortRootUnit hij (-c) : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
        (negativeSumShortRootUnit hij c : GL (Fin (m + m)) R)⁻¹ := by
  simp

/-- Swapping the two indices does not change a positive-sum short-root homomorphism. -/
theorem positiveSumShortRootHom_swap {i j : Fin m} (hij : i ≠ j) :
    positiveSumShortRootHom (R := R) hij = positiveSumShortRootHom hij.symm := by
  apply MonoidHom.ext
  intro c
  rw [positiveSumShortRootHom_apply, positiveSumShortRootHom_apply]
  apply Subtype.ext
  rw [coe_positiveSumShortRootUnit, coe_positiveSumShortRootUnit]
  exact (commute_transvectionUnit
    (Fin.finSumFinEquiv_inl_ne_inr i j) (Fin.finSumFinEquiv_inl_ne_inr j i)
    (Fin.finSumFinEquiv_inr_ne_inl j j) (Fin.finSumFinEquiv_inr_ne_inl i i)
    c.toAdd c.toAdd).eq

/-- Swapping the two indices does not change a negative-sum short-root homomorphism. -/
theorem negativeSumShortRootHom_swap {i j : Fin m} (hij : i ≠ j) :
    negativeSumShortRootHom (R := R) hij = negativeSumShortRootHom hij.symm := by
  apply MonoidHom.ext
  intro c
  rw [negativeSumShortRootHom_apply, negativeSumShortRootHom_apply]
  apply Subtype.ext
  rw [coe_negativeSumShortRootUnit, coe_negativeSumShortRootUnit]
  exact (commute_transvectionUnit
    (Fin.finSumFinEquiv_inr_ne_inl i j) (Fin.finSumFinEquiv_inr_ne_inl j i)
    (Fin.finSumFinEquiv_inl_ne_inr j j) (Fin.finSumFinEquiv_inl_ne_inr i i)
    c.toAdd c.toAdd).eq

/-- Difference short-root elements commute with change of coefficient ring. -/
@[simp]
theorem map_differenceShortRootUnit {S : Type*} [CommRing S]
    (f : R →+* S) {i j : Fin m} (hij : i ≠ j) (c : R) :
    GLSymplecticFin.map m R f (differenceShortRootUnit hij c) =
      differenceShortRootUnit hij (f c) := by
  apply Subtype.ext
  simp [coe_differenceShortRootUnit]

/-- Positive-sum short-root elements commute with change of coefficient ring. -/
@[simp]
theorem map_positiveSumShortRootUnit {S : Type*} [CommRing S]
    (f : R →+* S) {i j : Fin m} (hij : i ≠ j) (c : R) :
    GLSymplecticFin.map m R f (positiveSumShortRootUnit hij c) =
      positiveSumShortRootUnit hij (f c) := by
  apply Subtype.ext
  rw [GLSymplecticFin.coe_map, coe_positiveSumShortRootUnit,
    coe_positiveSumShortRootUnit, map_mul, map_transvectionUnit,
    map_transvectionUnit]

/-- Negative-sum short-root elements commute with change of coefficient ring. -/
@[simp]
theorem map_negativeSumShortRootUnit {S : Type*} [CommRing S]
    (f : R →+* S) {i j : Fin m} (hij : i ≠ j) (c : R) :
    GLSymplecticFin.map m R f (negativeSumShortRootUnit hij c) =
      negativeSumShortRootUnit hij (f c) := by
  apply Subtype.ext
  rw [GLSymplecticFin.coe_map, coe_negativeSumShortRootUnit,
    coe_negativeSumShortRootUnit, map_mul, map_transvectionUnit,
    map_transvectionUnit]

/-- The `(i,j)` entry recovers the parameter of a difference short-root element. -/
theorem differenceShortRootUnit_apply_inl_inl {i j : Fin m} (hij : i ≠ j) (c : R) :
    (((differenceShortRootUnit hij c : GLSymplecticFin m R) :
        GL (Fin (m + m)) R) : Matrix (Fin (m + m)) (Fin (m + m)) R)
      (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = c := by
  rw [coe_differenceShortRootUnit, Units.val_mul,
    coe_transvectionUnit, coe_transvectionUnit]
  rw [Matrix.mul_transvection_apply_of_ne
    (hb := Fin.finSumFinEquiv_inl_ne_inr j i)]
  simp [Matrix.transvection, Matrix.single, hij]

/-- The `(i,m+j)` entry recovers the parameter of a positive-sum short-root element. -/
theorem positiveSumShortRootUnit_apply_inl_inr {i j : Fin m} (hij : i ≠ j) (c : R) :
    (((positiveSumShortRootUnit hij c : GLSymplecticFin m R) :
        GL (Fin (m + m)) R) : Matrix (Fin (m + m)) (Fin (m + m)) R)
      (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = c := by
  rw [coe_positiveSumShortRootUnit, Units.val_mul,
    coe_transvectionUnit, coe_transvectionUnit]
  rw [Matrix.mul_transvection_apply_of_ne
    (hb := differenceShortRoot_second_indices_ne hij)]
  have hcross : Fin.castAdd m i ≠ j.addNat m := by
    simpa only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.natAdd_eq_addNat] using
      Fin.finSumFinEquiv_inl_ne_inr i j
  simp [Matrix.transvection, Matrix.single, hcross]

/-- The `(m+i,j)` entry recovers the parameter of a negative-sum short-root element. -/
theorem negativeSumShortRootUnit_apply_inr_inl {i j : Fin m} (hij : i ≠ j) (c : R) :
    (((negativeSumShortRootUnit hij c : GLSymplecticFin m R) :
        GL (Fin (m + m)) R) : Matrix (Fin (m + m)) (Fin (m + m)) R)
      (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = c := by
  rw [coe_negativeSumShortRootUnit, Units.val_mul,
    coe_transvectionUnit, coe_transvectionUnit]
  rw [Matrix.mul_transvection_apply_of_ne
    (hb := differenceShortRoot_first_indices_ne hij.symm)]
  have hcross : i.addNat m ≠ Fin.castAdd m j := by
    simpa only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.natAdd_eq_addNat] using
      Fin.finSumFinEquiv_inr_ne_inl i j
  simp [Matrix.transvection, Matrix.single, hcross]

/-- Distinct parameters give distinct difference short-root elements. -/
theorem differenceShortRootUnit_injective {i j : Fin m} (hij : i ≠ j) :
    Function.Injective (differenceShortRootUnit (R := R) hij) := by
  intro c d h
  simpa only [differenceShortRootUnit_apply_inl_inl hij] using congrArg
    (fun g : GLSymplecticFin m R ↦
      (((g : GL (Fin (m + m)) R) : Matrix (Fin (m + m)) (Fin (m + m)) R)
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)))) h

/-- Distinct parameters give distinct positive-sum short-root elements. -/
theorem positiveSumShortRootUnit_injective {i j : Fin m} (hij : i ≠ j) :
    Function.Injective (positiveSumShortRootUnit (R := R) hij) := by
  intro c d h
  simpa only [positiveSumShortRootUnit_apply_inl_inr hij] using congrArg
    (fun g : GLSymplecticFin m R ↦
      (((g : GL (Fin (m + m)) R) : Matrix (Fin (m + m)) (Fin (m + m)) R)
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)))) h

/-- Distinct parameters give distinct negative-sum short-root elements. -/
theorem negativeSumShortRootUnit_injective {i j : Fin m} (hij : i ≠ j) :
    Function.Injective (negativeSumShortRootUnit (R := R) hij) := by
  intro c d h
  simpa only [negativeSumShortRootUnit_apply_inr_inl hij] using congrArg
    (fun g : GLSymplecticFin m R ↦
      (((g : GL (Fin (m + m)) R) : Matrix (Fin (m + m)) (Fin (m + m)) R)
        (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)))) h

/-- The three uniform families of short roots in the standard type-`Cₘ` realization.

The difference family is ordered: swapping `i` and `j` changes `eᵢ-eⱼ` to its negative. The two
sum families are symmetric in `i` and `j`. -/
inductive ShortRootFamily
  | difference
  | positiveSum
  | negativeSum
  deriving DecidableEq

namespace ShortRootFamily

/-- The matrix one-parameter subgroup belonging to a family of short roots. -/
def hom (family : ShortRootFamily) {i j : Fin m} (hij : i ≠ j) :
    Multiplicative R →* GLSymplecticFin m R :=
  match family with
  | difference => differenceShortRootHom hij
  | positiveSum => positiveSumShortRootHom hij
  | negativeSum => negativeSumShortRootHom hij

/-- The difference family specializes to the concrete difference short-root homomorphism. -/
@[simp]
theorem hom_difference {i j : Fin m} (hij : i ≠ j) :
    (ShortRootFamily.difference).hom (R := R) hij = differenceShortRootHom hij := by
  rw [hom]

/-- The positive-sum family specializes to the concrete positive-sum short-root homomorphism. -/
@[simp]
theorem hom_positiveSum {i j : Fin m} (hij : i ≠ j) :
    (ShortRootFamily.positiveSum).hom (R := R) hij = positiveSumShortRootHom hij := by
  rw [hom]

/-- The negative-sum family specializes to the concrete negative-sum short-root homomorphism. -/
@[simp]
theorem hom_negativeSum {i j : Fin m} (hij : i ≠ j) :
    (ShortRootFamily.negativeSum).hom (R := R) hij = negativeSumShortRootHom hij := by
  rw [hom]

/-- Evaluating a short-root one-parameter subgroup commutes with change of coefficients. -/
@[simp]
theorem map_hom_apply {S : Type v} [CommRing S] (family : ShortRootFamily)
    (f : R →+* S) {i j : Fin m} (hij : i ≠ j) (c : Multiplicative R) :
    GLSymplecticFin.map m R f (family.hom hij c) =
      family.hom hij (Multiplicative.ofAdd (f c.toAdd)) := by
  cases family <;> simp [hom]

/-- Every short-root one-parameter subgroup is injective. -/
theorem hom_injective (family : ShortRootFamily) {i j : Fin m} (hij : i ≠ j) :
    Function.Injective (family.hom (R := R) hij) := by
  intro c d h
  apply Multiplicative.toAdd.injective
  cases family
  · apply differenceShortRootUnit_injective hij
    simpa only [hom_difference, differenceShortRootHom_apply] using h
  · apply positiveSumShortRootUnit_injective hij
    simpa only [hom_positiveSum, positiveSumShortRootHom_apply] using h
  · apply negativeSumShortRootUnit_injective hij
    simpa only [hom_negativeSum, negativeSumShortRootHom_apply] using h

end ShortRootFamily

end TauCeti.GLSymplecticFin
