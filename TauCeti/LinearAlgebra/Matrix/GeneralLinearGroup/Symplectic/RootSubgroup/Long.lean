/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Sum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Long-root transvection subgroups of the symplectic group

For an arbitrary commutative ring `R` (including the zero ring, with no nontriviality, rank, or
characteristic hypothesis) and `m : ℕ`, this file constructs the elementary one-parameter
subgroups belonging to the long roots `±2eᵢ` in `Fin (m + m)` coordinates inside
`TauCeti.GLSymplecticFin m R`.

The short-root one-parameter subgroups live in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Short`, the uniform index
for all five root families lives in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Index`, and the
scheme-level root-subgroup morphisms live in
`TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic`.

## Main declarations

* `TauCeti.GLSymplecticFin.reindexGL_transvectionUnit`: reindexing a `Fin (m + m)` transvection
  along `finSumFinEquiv` recovers the corresponding sum-indexed transvection.
* `TauCeti.GLSymplecticFin.positiveLongRootTransvectionUnit` and
  `negativeLongRootTransvectionUnit`: the elementary matrices `x_{±2eᵢ}(c)` in
  `TauCeti.GLSymplecticFin`.
* `TauCeti.GLSymplecticFin.positiveLongRootTransvectionHom` and
  `negativeLongRootTransvectionHom`: the two families of long-root one-parameter subgroups.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10(c), where `Sp₂ₙ` is introduced as the subgroup
  of `GL₂ₙ` preserving a nondegenerate alternating form.
-/

public section

open Matrix

namespace TauCeti.GLSymplecticFin

universe u

variable {m : ℕ} {R : Type u} [CommRing R]

/-- Reindexing a transvection from `Fin (m + m)` coordinates to sum coordinates recovers the
transvection at the corresponding sum indices. -/
@[simp]
theorem reindexGL_transvectionUnit (i j : Fin m ⊕ Fin m) (hij : i ≠ j) (c : R) :
    Equiv.reindexGL finSumFinEquiv.symm R
        (transvectionUnit (finSumFinEquiv.injective.ne hij) c) =
      transvectionUnit hij c := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  simp only [Equiv.coe_reindexGL, Equiv.symm_symm, coe_transvectionUnit,
    Matrix.submatrix_apply]
  simp [Matrix.transvection, Matrix.single, Matrix.one_apply,
    finSumFinEquiv.injective.eq_iff]

private theorem upperLongRoot_mem (i : Fin m) (c : R) :
    transvectionUnit (Sum.inl_ne_inr : (Sum.inl i : Fin m ⊕ Fin m) ≠ Sum.inr i) c ∈
      GLSymplectic (Fin m) R := by
  rw [GLSymplectic.mem_iff_mem_symplecticGroup]
  have hmatrix :
      (transvectionUnit
          (Sum.inl_ne_inr : (Sum.inl i : Fin m ⊕ Fin m) ≠ Sum.inr i) c :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
        Matrix.fromBlocks 1 (Matrix.single i i c) 0 1 := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.transvection, Matrix.single, Matrix.fromBlocks, Matrix.one_apply]
  rw [hmatrix]
  exact SymplecticGroup.fromBlocks_upper_mem_iff.mpr (by simp)

private theorem lowerLongRoot_mem (i : Fin m) (c : R) :
    transvectionUnit (Sum.inr_ne_inl : (Sum.inr i : Fin m ⊕ Fin m) ≠ Sum.inl i) c ∈
      GLSymplectic (Fin m) R := by
  rw [GLSymplectic.mem_iff_mem_symplecticGroup]
  have hmatrix :
      (transvectionUnit
          (Sum.inr_ne_inl : (Sum.inr i : Fin m ⊕ Fin m) ≠ Sum.inl i) c :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
        Matrix.fromBlocks 1 0 (Matrix.single i i c) 1 := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.transvection, Matrix.single, Matrix.fromBlocks, Matrix.one_apply]
  rw [hmatrix]
  exact SymplecticGroup.fromBlocks_lower_mem_iff.mpr (by simp)

/-- The symplectic matrix `x_{2eᵢ}(c) = 1 + c E_{i,m+i}`, in `Fin (m + m)` coordinates. -/
def positiveLongRootTransvectionUnit (i : Fin m) (c : R) : GLSymplecticFin m R :=
  ⟨transvectionUnit (Fin.finSumFinEquiv_inl_ne_inr i i) c, by
    rw [mem_iff_reindexGL, reindexGL_transvectionUnit]
    exact upperLongRoot_mem i c⟩

/-- The matrix underlying the positive long-root transvection is the corresponding elementary
transvection. -/
@[simp]
theorem coe_positiveLongRootTransvectionUnit (i : Fin m) (c : R) :
    ((positiveLongRootTransvectionUnit i c : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      transvectionUnit (Fin.finSumFinEquiv_inl_ne_inr i i) c :=
  (rfl)

/-- The symplectic matrix `x_{-2eᵢ}(c) = 1 + c E_{m+i,i}`, in `Fin (m + m)` coordinates. -/
def negativeLongRootTransvectionUnit (i : Fin m) (c : R) : GLSymplecticFin m R :=
  ⟨transvectionUnit (Fin.finSumFinEquiv_inr_ne_inl i i) c, by
    rw [mem_iff_reindexGL, reindexGL_transvectionUnit]
    exact lowerLongRoot_mem i c⟩

/-- The matrix underlying the negative long-root transvection is the corresponding elementary
transvection. -/
@[simp]
theorem coe_negativeLongRootTransvectionUnit (i : Fin m) (c : R) :
    ((negativeLongRootTransvectionUnit i c : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      transvectionUnit (Fin.finSumFinEquiv_inr_ne_inl i i) c :=
  (rfl)

/-- The positive long root acts by one elementary row addition. -/
theorem coe_positiveLongRootTransvectionUnit_eq_one_add_single (i : Fin m) (c : R) :
    (((positiveLongRootTransvectionUnit i c : GLSymplecticFin m R) : GL (Fin (m + m)) R) :
        Matrix (Fin (m + m)) (Fin (m + m)) R) =
      1 + Matrix.single (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr i)) c := by
  rw [coe_positiveLongRootTransvectionUnit, coe_transvectionUnit_eq_one_add_single]

/-- The negative long root acts by one elementary row addition. -/
theorem coe_negativeLongRootTransvectionUnit_eq_one_add_single (i : Fin m) (c : R) :
    (((negativeLongRootTransvectionUnit i c : GLSymplecticFin m R) : GL (Fin (m + m)) R) :
        Matrix (Fin (m + m)) (Fin (m + m)) R) =
      1 + Matrix.single (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl i)) c := by
  rw [coe_negativeLongRootTransvectionUnit, coe_transvectionUnit_eq_one_add_single]

/-- The positive long-root transvections form a one-parameter subgroup. -/
def positiveLongRootTransvectionHom (i : Fin m) :
    Multiplicative R →* GLSymplecticFin m R where
  toFun c := positiveLongRootTransvectionUnit i (Multiplicative.toAdd c)
  map_one' := Subtype.ext (transvectionUnit_zero _)
  map_mul' c d :=
    Subtype.ext (transvectionUnit_add _ (Multiplicative.toAdd c) (Multiplicative.toAdd d))

/-- The negative long-root transvections form a one-parameter subgroup. -/
def negativeLongRootTransvectionHom (i : Fin m) :
    Multiplicative R →* GLSymplecticFin m R where
  toFun c := negativeLongRootTransvectionUnit i (Multiplicative.toAdd c)
  map_one' := Subtype.ext (transvectionUnit_zero _)
  map_mul' c d :=
    Subtype.ext (transvectionUnit_add _ (Multiplicative.toAdd c) (Multiplicative.toAdd d))

/-- The positive long-root one-parameter subgroup sends `c` to the transvection with parameter
`Multiplicative.toAdd c`. -/
@[simp]
theorem positiveLongRootTransvectionHom_apply (i : Fin m) (c : Multiplicative R) :
    positiveLongRootTransvectionHom i c =
      positiveLongRootTransvectionUnit i (Multiplicative.toAdd c) :=
  (rfl)

/-- The negative long-root one-parameter subgroup sends `c` to the transvection with parameter
`Multiplicative.toAdd c`. -/
@[simp]
theorem negativeLongRootTransvectionHom_apply (i : Fin m) (c : Multiplicative R) :
    negativeLongRootTransvectionHom i c =
      negativeLongRootTransvectionUnit i (Multiplicative.toAdd c) :=
  (rfl)

/-- Adding parameters multiplies positive long-root transvections. -/
@[simp]
theorem positiveLongRootTransvectionUnit_add (i : Fin m) (c d : R) :
    positiveLongRootTransvectionUnit i (c + d) =
      positiveLongRootTransvectionUnit i c * positiveLongRootTransvectionUnit i d := by
  simpa only [positiveLongRootTransvectionHom_apply, toAdd_ofAdd, toAdd_mul] using
    ((positiveLongRootTransvectionHom (R := R) i).map_mul
      (Multiplicative.ofAdd c) (Multiplicative.ofAdd d))

/-- The positive long-root transvection with parameter `0` is the identity. -/
@[simp]
theorem positiveLongRootTransvectionUnit_zero (i : Fin m) :
    positiveLongRootTransvectionUnit (R := R) i 0 = 1 := by
  simpa only [positiveLongRootTransvectionHom_apply, toAdd_one] using
    map_one (positiveLongRootTransvectionHom (R := R) i)

/-- Negating the parameter of a positive long-root transvection inverts it. -/
@[simp]
theorem positiveLongRootTransvectionUnit_neg (i : Fin m) (c : R) :
    positiveLongRootTransvectionUnit i (-c) =
      (positiveLongRootTransvectionUnit i c)⁻¹ := by
  simpa only [positiveLongRootTransvectionHom_apply, toAdd_ofAdd, toAdd_inv] using
    map_inv (positiveLongRootTransvectionHom (R := R) i) (Multiplicative.ofAdd c)

/-- Adding parameters multiplies negative long-root transvections. -/
@[simp]
theorem negativeLongRootTransvectionUnit_add (i : Fin m) (c d : R) :
    negativeLongRootTransvectionUnit i (c + d) =
      negativeLongRootTransvectionUnit i c * negativeLongRootTransvectionUnit i d := by
  simpa only [negativeLongRootTransvectionHom_apply, toAdd_ofAdd, toAdd_mul] using
    ((negativeLongRootTransvectionHom (R := R) i).map_mul
      (Multiplicative.ofAdd c) (Multiplicative.ofAdd d))

/-- The negative long-root transvection with parameter `0` is the identity. -/
@[simp]
theorem negativeLongRootTransvectionUnit_zero (i : Fin m) :
    negativeLongRootTransvectionUnit (R := R) i 0 = 1 := by
  simpa only [negativeLongRootTransvectionHom_apply, toAdd_one] using
    map_one (negativeLongRootTransvectionHom (R := R) i)

/-- Negating the parameter of a negative long-root transvection inverts it. -/
@[simp]
theorem negativeLongRootTransvectionUnit_neg (i : Fin m) (c : R) :
    negativeLongRootTransvectionUnit i (-c) =
      (negativeLongRootTransvectionUnit i c)⁻¹ := by
  simpa only [negativeLongRootTransvectionHom_apply, toAdd_ofAdd, toAdd_inv] using
    map_inv (negativeLongRootTransvectionHom (R := R) i) (Multiplicative.ofAdd c)

/-- Positive long-root transvections are natural in the coefficient ring. -/
@[simp]
theorem map_positiveLongRootTransvectionUnit {S : Type*} [CommRing S]
    (f : R →+* S) (i : Fin m) (c : R) :
    GLSymplecticFin.map m R f (positiveLongRootTransvectionUnit i c) =
      positiveLongRootTransvectionUnit i (f c) := by
  apply Subtype.ext
  rw [GLSymplecticFin.coe_map, coe_positiveLongRootTransvectionUnit,
    coe_positiveLongRootTransvectionUnit, map_transvectionUnit]

/-- Negative long-root transvections are natural in the coefficient ring. -/
@[simp]
theorem map_negativeLongRootTransvectionUnit {S : Type*} [CommRing S]
    (f : R →+* S) (i : Fin m) (c : R) :
    GLSymplecticFin.map m R f (negativeLongRootTransvectionUnit i c) =
      negativeLongRootTransvectionUnit i (f c) := by
  apply Subtype.ext
  rw [GLSymplecticFin.coe_map, coe_negativeLongRootTransvectionUnit,
    coe_negativeLongRootTransvectionUnit, map_transvectionUnit]

/-- Distinct parameters give distinct positive long-root transvections. -/
theorem positiveLongRootTransvectionUnit_injective (i : Fin m) :
    Function.Injective (positiveLongRootTransvectionUnit (R := R) i) :=
  fun _ _ h => transvectionUnit_injective (Fin.finSumFinEquiv_inl_ne_inr i i)
    (congrArg (fun g : GLSymplecticFin m R => (g : GL (Fin (m + m)) R)) h)

/-- Distinct parameters give distinct negative long-root transvections. -/
theorem negativeLongRootTransvectionUnit_injective (i : Fin m) :
    Function.Injective (negativeLongRootTransvectionUnit (R := R) i) :=
  fun _ _ h => transvectionUnit_injective (Fin.finSumFinEquiv_inr_ne_inl i i)
    (congrArg (fun g : GLSymplecticFin m R => (g : GL (Fin (m + m)) R)) h)

end TauCeti.GLSymplecticFin
