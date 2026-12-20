/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.Units
public import TauCeti.FieldTheory.RatFunc.RescaleEval
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Regularity and singular support of rational matrices

A point is outside the singular support of an invertible matrix when the matrix is
regular there and evaluates to an invertible matrix.
-/

public noncomputable section

open TauCeti.RationalSpecialization

namespace Matrix

section SingularSupport

variable {K : Type*} [Field K]

/-- A matrix over `RatFunc K` is regular at `t : K` when every entry lies in
`TauCeti.RationalSpecialization.regularSubring t`. -/
def IsRegularMatrixAt {m n : Type*} (t : K) (M : Matrix m n (RatFunc K)) : Prop :=
  ∀ i j, M i j ∈ regularSubring t

/-- Unfolding characterization of entrywise regularity of a matrix at `t`. -/
@[simp]
theorem isRegularMatrixAt_iff {m n : Type*} {t : K} {M : Matrix m n (RatFunc K)} :
    IsRegularMatrixAt t M ↔ ∀ i j, M i j ∈ regularSubring t :=
  (Iff.rfl)

/-- The zero matrix is regular at every point `t`. -/
theorem IsRegularMatrixAt.zero {m n : Type*} (t : K) :
    IsRegularMatrixAt t (0 : Matrix m n (RatFunc K)) :=
  fun _ _ ↦ zero_mem _

/-- The identity matrix is regular at every point `t`. -/
@[simp↓]
theorem IsRegularMatrixAt.one {n : Type*} [DecidableEq n] (t : K) :
    IsRegularMatrixAt t (1 : Matrix n n (RatFunc K)) := by
  rw [← Matrix.diagonal_one]
  exact (Matrix.diagonal_mem_matrix_iff (zero_mem (regularSubring t))).mpr fun _ ↦ one_mem _

/-- Sums of matrices regular at `t` are regular at `t`. -/
theorem IsRegularMatrixAt.add {m n : Type*} {t : K} {M N : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    IsRegularMatrixAt t (M + N) :=
  fun i j ↦ add_mem (hM i j) (hN i j)

/-- The negation of a matrix regular at `t` is regular at `t`. -/
theorem IsRegularMatrixAt.neg {m n : Type*} {t : K} {M : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) : IsRegularMatrixAt t (-M) :=
  fun i j ↦ neg_mem (hM i j)

/-- Differences of matrices regular at `t` are regular at `t`. -/
theorem IsRegularMatrixAt.sub {m n : Type*} {t : K} {M N : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    IsRegularMatrixAt t (M - N) :=
  fun i j ↦ sub_mem (hM i j) (hN i j)

/-- Products of matrices regular at `t` are regular at `t`. -/
theorem IsRegularMatrixAt.mul {m k n : Type*} [Fintype k] {t : K}
    {M : Matrix m k (RatFunc K)} {N : Matrix k n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    IsRegularMatrixAt t (M * N) :=
  Matrix.mul_apply_mem hM hN

/-- A rescaled matrix `M.map (rescale q)` is regular at `t` iff `M` is regular at `q * t`. -/
@[simp↓]
theorem isRegularMatrixAt_map_rescale_iff {m n : Type*} (q : Kˣ) (t : K)
    (M : Matrix m n (RatFunc K)) :
    IsRegularMatrixAt t (M.map (TauCeti.RatFunc.rescale q)) ↔
      IsRegularMatrixAt ((q : K) * t) M := by
  simp only [isRegularMatrixAt_iff, Matrix.map_apply,
    _root_.RatFunc.rescale_mem_regularSubring_iff]

/-- Entrywise total evaluation of a rescaled matrix at `t` equals evaluation at `q * t`. -/
@[simp↓]
theorem map_eval_map_rescale {m n : Type*} (q : Kˣ) (t : K)
    (M : Matrix m n (RatFunc K)) :
    (M.map (TauCeti.RatFunc.rescale q)).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) * t)) := by
  ext i j
  simp only [Matrix.map_apply, _root_.RatFunc.eval_rescale]

/-- Entrywise evaluation is additive on matrices regular at `t`. -/
theorem map_eval_add_of_isRegularMatrixAt {m n : Type*} {t : K}
    {M N : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    (M + N).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) t) +
        N.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  ext i j
  have h := map_add (regularEval t) ⟨M i j, hM i j⟩ ⟨N i j, hN i j⟩
  rw [regularEval_apply, regularEval_apply, regularEval_apply, Subring.coe_add] at h
  simpa only [Matrix.map_apply, Matrix.add_apply] using h

/-- Entrywise evaluation is subtractive on matrices regular at `t`. -/
theorem map_eval_sub_of_isRegularMatrixAt {m n : Type*} {t : K}
    {M N : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    (M - N).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) t) -
        N.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  ext i j
  have h := map_sub (regularEval t) ⟨M i j, hM i j⟩ ⟨N i j, hN i j⟩
  rw [regularEval_apply, regularEval_apply, regularEval_apply, AddSubgroupClass.coe_sub] at h
  simpa only [Matrix.map_apply, Matrix.sub_apply] using h

/-- Entrywise evaluation is multiplicative on matrices regular at `t`. -/
theorem map_eval_mul_of_isRegularMatrixAt {m k n : Type*} [Fintype k] {t : K}
    {M : Matrix m k (RatFunc K)} {N : Matrix k n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    (M * N).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) t) *
        N.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  obtain ⟨M₀, hM₀⟩ := Matrix.exists_map_subtype_val_eq hM
  obtain ⟨N₀, hN₀⟩ := Matrix.exists_map_subtype_val_eq hN
  have hM₀' : M₀.map (regularSubring t).subtype = M := hM₀
  have hN₀' : N₀.map (regularSubring t).subtype = N := hN₀
  have heval : (_root_.RatFunc.eval (RingHom.id K) t) ∘
      (regularSubring t).subtype = ⇑(regularEval t) :=
    funext fun f ↦ (regularEval_apply t f).symm
  rw [← hM₀', ← hN₀', ← Matrix.map_mul (f := (regularSubring t).subtype)]
  simp only [Matrix.map_map, heval]
  exact Matrix.map_mul (f := regularEval t)

/-- A finite matrix over `RatFunc K` fails to be regular at only finitely many points. -/
theorem finite_setOf_not_isRegularMatrixAt {m n : Type*} [Finite m] [Finite n]
    (M : Matrix m n (RatFunc K)) :
    {t : K | ¬ IsRegularMatrixAt t M}.Finite := by
  have heq : {t : K | ¬ IsRegularMatrixAt t M} =
      ⋃ p : m × n, {t : K | M p.1 p.2 ∉ regularSubring t} := by
    ext t
    simp [isRegularMatrixAt_iff, not_forall]
  rw [heq]
  exact Set.finite_iUnion fun p ↦ _root_.RatFunc.finite_setOf_notMem_regularSubring (M p.1 p.2)

namespace GeneralLinearGroup

/-- The finite singular support of `A ∈ GL n (RatFunc K)`: points where `A` or `A⁻¹` has a
pole. -/
def singularSupport {n : Type*} [Fintype n] [DecidableEq n] (A : GL n (RatFunc K)) : Set K :=
  {t : K | ¬ IsRegularMatrixAt t A.val ∨ ¬ IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val}

/-- Membership in `singularSupport A`: `A` or `A⁻¹` fails to be regular at `t`. -/
@[simp]
theorem mem_singularSupport {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∈ singularSupport A ↔
      ¬ IsRegularMatrixAt t A.val ∨ ¬ IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val :=
  (Iff.rfl)

/-- A point lies outside `singularSupport A` iff both `A` and `A⁻¹` are regular there. -/
theorem notMem_singularSupport_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∉ singularSupport A ↔
      IsRegularMatrixAt t A.val ∧ IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val := by
  simp [singularSupport, not_or]

/-- A point lies outside `singularSupport A` iff `A` is regular there and its evaluated matrix
is invertible. -/
theorem notMem_singularSupport_iff_isUnit_map_eval {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∉ singularSupport A ↔
      IsRegularMatrixAt t A.val ∧
        IsUnit (A.val.map (_root_.RatFunc.eval (RingHom.id K) t)) := by
  rw [notMem_singularSupport_iff, isRegularMatrixAt_iff, isRegularMatrixAt_iff,
    ← GeneralLinearGroup.mem_range_map_subtype_iff (regularSubring t)]
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨fun i j ↦ (U.val i j).property, GeneralLinearGroup.map (regularEval t) U, ?_⟩
    ext i j
    rw [GeneralLinearGroup.map_apply, regularEval_apply]
    rfl
  · rintro ⟨hA, hu⟩
    let A₀ : Matrix n n (regularSubring t) := fun i j ↦ ⟨A.val i j, hA i j⟩
    have hmap : A₀.map (regularEval t) = A.val.map (_root_.RatFunc.eval (RingHom.id K) t) := by
      ext i j; rw [Matrix.map_apply, Matrix.map_apply, regularEval_apply]
    let := IsLocalHom.of_surjective (regularEval t) (regularEval_surjective t)
    rw [← hmap] at hu
    obtain ⟨U, hU⟩ := (Matrix.isUnit_map_iff (regularEval t) A₀).mp hu
    have hmapA : GeneralLinearGroup.map (regularSubring t).subtype U = A :=
      Units.ext (Matrix.ext fun i j ↦ by
        simp only [GeneralLinearGroup.map_apply, hU, A₀]; rfl)
    exact ⟨U, hmapA⟩

/-- The singular support of an invertible rational matrix is finite. -/
theorem finite_singularSupport {n : Type*} [Fintype n] [DecidableEq n]
    (A : GL n (RatFunc K)) : (singularSupport A).Finite :=
  (finite_setOf_not_isRegularMatrixAt A.val).union
    (finite_setOf_not_isRegularMatrixAt (A⁻¹ : GL n (RatFunc K)).val)

/-- When `Kˣ ⧸ Subgroup.zpowers q` is infinite, there is a basepoint whose full `q^ℤ`-orbit
avoids the singular supports of any two invertible rational systems. -/
theorem exists_orbit_disjoint_singularSupport {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (q : Kˣ) [Infinite (Kˣ ⧸ Subgroup.zpowers q)]
    (A : GL n (RatFunc K)) (B : GL m (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ singularSupport A ∪ singularSupport B :=
  Units.exists_zpow_mul_notMem_of_finite q
    ((finite_singularSupport A).union (finite_singularSupport B))

/-- When `Kˣ ⧸ Subgroup.zpowers q` is infinite, there is a basepoint whose full `q^ℤ`-orbit
avoids the singular supports of any finite family of invertible rational systems. -/
theorem exists_orbit_disjoint_iUnion_singularSupport {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] (q : Kˣ) [Infinite (Kˣ ⧸ Subgroup.zpowers q)]
    (A : ι → GL n (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ ⋃ i, singularSupport (A i) :=
  Units.exists_zpow_mul_notMem_of_finite q
    (Set.finite_iUnion fun i ↦ finite_singularSupport (A i))

/-- Over an uncountable field `K`, there is a basepoint whose full `q^ℤ`-orbit avoids the
singular supports of any countable family of invertible rational systems. -/
theorem exists_orbit_disjoint_iUnion_singularSupport_of_countable {ι n : Type*} [Countable ι]
    [Fintype n] [DecidableEq n] (q : Kˣ) [Uncountable K] (A : ι → GL n (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ ⋃ i, singularSupport (A i) :=
  Units.exists_zpow_mul_notMem_of_countable q
    (Set.countable_iUnion fun i ↦ (finite_singularSupport (A i)).countable)

end GeneralLinearGroup

end SingularSupport

end Matrix
