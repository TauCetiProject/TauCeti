/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Transvections in the upper-unitriangular group

For a ring `R` and `i < j`, the transvection `e_ij(c) = 1 + c Eᵢⱼ` is upper unitriangular. This
file bundles it as an element `TauCeti.UpperUnitriangularGroup.transvection` of `Uₘ(R)` and
transfers the basic API of `TauCeti.transvectionUnit`: injectivity in the parameter, additivity,
inverses and the Chevalley commutator relation `[e_ij(c), e_jl(d)] = e_il(cd)`. It also records
the effect of right multiplication by `e_ij(c)` on the entries of a matrix, a column operation, and
splits off the transvection at a pair of indices `i < j` from an upper-unitriangular matrix.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.transvection`: the transvection `e_ij(c)`, `i < j`, as an
  element of `Uₘ(R)`.
* `TauCeti.UpperUnitriangularGroup.simpleRootSubgroup`: the root subgroup `{1 + c Eᵢ,ᵢ₊₁}` of
  `GLₙ₊₁(R)` for a simple root.
* `TauCeti.UpperUnitriangularGroup.upperUnitriangularEntries_transvection`: the entries of
  `e_ij(c)` above the diagonal.
* `TauCeti.UpperUnitriangularGroup.commutatorElement_transvection`: the Chevalley commutator
  relation in `Uₘ(R)`.
* `TauCeti.UpperUnitriangularGroup.coe_mul_transvection_apply`: right multiplication by
  `e_ij(c)` adds `c` times column `i` to column `j`.
* `TauCeti.UpperUnitriangularGroup.exists_eq_mul_transvectionUnit`,
  `TauCeti.UpperUnitriangularGroup.exists_eq_transvectionUnit_mul`: splitting off the transvection
  at a pair of indices `i < j`, on the right and on the left.
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti.UpperUnitriangularGroup

universe u

variable {R : Type u} [Ring R] {m : Type*} [Fintype m] [LinearOrder m] {i j l : m}

/-- The transvection `e_ij(c) = 1 + c Eᵢⱼ` with `i < j`, as an element of `Uₘ(R)`. -/
def transvection (hij : i < j) (c : R) : upperUnitriangularGroup m R :=
  ⟨transvectionUnit hij.ne c, by
    rw [mem_iff, isUpperUnitriangular_def]
    refine ⟨fun k l hlk ↦ ?_, fun k ↦ ?_⟩
    · have hlk' : l < k := hlk
      have hkl : ¬(i = k ∧ j = l) := fun h ↦ by
        obtain ⟨rfl, rfl⟩ := h
        exact hlk'.not_gt hij
      simp [coe_transvectionUnit_eq_one_add_single, hkl, one_apply_ne hlk'.ne']
    · have hkk : ¬(i = k ∧ j = k) := fun h ↦ hij.ne (h.1.trans h.2.symm)
      simp [coe_transvectionUnit_eq_one_add_single, hkk]⟩

/-- The underlying element of `GLₘ(R)` of `TauCeti.UpperUnitriangularGroup.transvection` is
`TauCeti.transvectionUnit`. -/
@[simp]
theorem coe_transvection (hij : i < j) (c : R) :
    ((transvection hij c : upperUnitriangularGroup m R) : GL m R) = transvectionUnit hij.ne c :=
  (rfl)

/-- The entry of `e_ij(c)` at `(i, j)` is `c`. -/
theorem coe_transvection_apply_same (hij : i < j) (c : R) :
    (((transvection hij c : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) i j = c := by
  rw [coe_transvection, coe_transvectionUnit_apply_same]

/-- Away from `(i, j)` the entries of `e_ij(c)` are those of the identity. -/
theorem coe_transvection_apply_of_ne (hij : i < j) (c : R) {a b : m} (h : ¬(i = a ∧ j = b)) :
    (((transvection hij c : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) a b =
      (1 : Matrix m m R) a b := by
  rw [coe_transvection, coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
    single_apply_of_ne _ _ _ _ _ h, add_zero]

/-- The only nonzero entry above the diagonal of `e_ij(c)` is `c`, at `(i, j)`. -/
@[simp]
theorem upperUnitriangularEntries_transvection (hij : i < j) (c : R) :
    upperUnitriangularEntries (transvection hij c : upperUnitriangularGroup m R) =
      Pi.single ⟨(i, j), hij⟩ c := by
  ext p
  rw [upperUnitriangularEntries_apply]
  by_cases h : p = ⟨(i, j), hij⟩
  · rw [h, Pi.single_eq_same, coe_transvection_apply_same]
  · rw [Pi.single_eq_of_ne h, coe_transvection_apply_of_ne _ _ fun h' ↦
      h (Subtype.ext (Prod.ext h'.1.symm h'.2.symm)), one_apply_ne p.property.ne]

/-- The value of `u (e_ij(c) - 1) v` is `u i * c * v j`. -/
theorem dotProduct_transvection_sub_one_mulVec (hij : i < j) (c : R) (u v : m → R) :
    u ⬝ᵥ (((((transvection hij c : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) - 1) *ᵥ
      v) = u i * c * v j := by
  rw [coe_transvection, coe_transvectionUnit_eq_one_add_single, add_sub_cancel_left,
    single_mulVec]
  simp [dotProduct, Function.update_apply, mul_assoc]

/-- Distinct parameters give distinct transvections. -/
theorem transvection_injective (hij : i < j) :
    Function.Injective (transvection (R := R) hij) := fun _ _ h ↦
  transvectionUnit_injective hij.ne (congrArg Subtype.val h :)

/-- Two transvections at the same position agree exactly when their parameters do. -/
@[simp]
theorem transvection_inj (hij : i < j) {c d : R} :
    transvection hij c = transvection hij d ↔ c = d :=
  (transvection_injective hij).eq_iff

/-- The transvection of parameter zero is the identity. -/
@[simp]
theorem transvection_zero (hij : i < j) : transvection hij (0 : R) = 1 :=
  Subtype.ext (transvectionUnit_zero hij.ne)

/-- A transvection is the identity exactly when its parameter is zero. -/
@[simp]
theorem transvection_eq_one_iff (hij : i < j) {c : R} : transvection hij c = 1 ↔ c = 0 := by
  rw [← transvection_zero hij, transvection_inj]

/-- The parameter of a transvection is additive. -/
@[simp]
theorem transvection_add (hij : i < j) (c d : R) :
    transvection hij (c + d) = transvection hij c * transvection hij d :=
  Subtype.ext (transvectionUnit_add hij.ne c d)

/-- The inverse of a transvection negates its parameter. -/
@[simp]
theorem transvection_inv (hij : i < j) (c : R) :
    (transvection hij c)⁻¹ = transvection hij (-c) :=
  Subtype.ext (transvectionUnit_inv hij.ne c)

/-- The Chevalley commutator relation in `Uₘ(R)`: `[e_ij(c), e_jl(d)] = e_il(cd)`. -/
theorem commutatorElement_transvection (hij : i < j) (hjl : j < l) (c d : R) :
    ⁅transvection hij c, transvection hjl d⁆ = transvection (hij.trans hjl) (c * d) :=
  Subtype.ext (commutatorElement_transvectionUnit hij.ne hjl.ne (hij.trans hjl).ne c d)

/-- Right multiplication by `e_ij(c)` adds `c` times column `i` to column `j`. -/
theorem coe_mul_transvection_apply (g : upperUnitriangularGroup m R) (hij : i < j)
    (c : R) (k l : m) :
    (((g * transvection hij c : upperUnitriangularGroup m R) : GL m R) : Matrix m m R) k l =
      ((g : GL m R) : Matrix m m R) k l +
        if l = j then ((g : GL m R) : Matrix m m R) k i * c else 0 := by
  simpa only [Subgroup.coe_mul, coe_transvection] using
    coe_mul_transvectionUnit_apply (g : GL m R) hij.ne c k l

/-- For `i < j`, an upper-unitriangular matrix is the product of one whose `(i, j)` entry vanishes
and, on the right, the transvection at `(i, j)`. -/
theorem exists_eq_mul_transvectionUnit (hij : i < j) {u : GL m R}
    (hu : u ∈ upperUnitriangularGroup m R) :
    ∃ u₀ ∈ upperUnitriangularGroup m R, (u₀ : Matrix m m R) i j = 0 ∧
      u = u₀ * transvectionUnit hij.ne ((u : Matrix m m R) i j) := by
  have ht := (transvection hij (-(u : Matrix m m R) i j)).property
  rw [coe_transvection] at ht
  refine ⟨_, mul_mem hu ht, ?_, ?_⟩
  · rw [coe_mul_transvectionUnit_apply, ite_eq_left rfl, (mem_iff.1 hu).apply_diag, one_mul,
      add_neg_cancel]
  · rw [mul_assoc, ← transvectionUnit_add, neg_add_cancel, transvectionUnit_zero, mul_one]

/-- For `i < j`, an upper-unitriangular matrix is the product of the transvection at `(i, j)` and,
on the right, an upper-unitriangular matrix whose `(i, j)` entry vanishes. -/
theorem exists_eq_transvectionUnit_mul (hij : i < j) {u : GL m R}
    (hu : u ∈ upperUnitriangularGroup m R) :
    ∃ u₀ ∈ upperUnitriangularGroup m R, (u₀ : Matrix m m R) i j = 0 ∧
      u = transvectionUnit hij.ne ((u : Matrix m m R) i j) * u₀ := by
  have ht := (transvection hij (-(u : Matrix m m R) i j)).property
  rw [coe_transvection] at ht
  refine ⟨_, mul_mem ht hu, ?_, ?_⟩
  · rw [Units.val_mul, coe_transvectionUnit_eq_one_add_single, add_mul, one_mul,
      Matrix.add_apply, Matrix.single_mul_apply_same, (mem_iff.1 hu).apply_diag, mul_one,
      add_neg_cancel]
  · rw [← mul_assoc, ← transvectionUnit_add, add_neg_cancel, transvectionUnit_zero, one_mul]

variable (R) in
/-- The root subgroup `{1 + c Eᵢ,ᵢ₊₁}` of `GLₙ₊₁(R)` for the `i`-th simple root. -/
def simpleRootSubgroup {n : ℕ} (i : Fin n) : Subgroup (GL (Fin (n + 1)) R) :=
  (transvectionHom i.castSucc_lt_succ.ne).range

@[simp]
theorem mem_simpleRootSubgroup_iff {n : ℕ} {i : Fin n} {g : GL (Fin (n + 1)) R} :
    g ∈ simpleRootSubgroup R i ↔ ∃ c, transvectionUnit i.castSucc_lt_succ.ne c = g := by
  simp [simpleRootSubgroup, Multiplicative.exists]

end TauCeti.UpperUnitriangularGroup
