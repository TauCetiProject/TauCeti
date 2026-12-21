/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MatrixPolynomialAlgebra
public import TauCeti.FieldTheory.RatFunc.NumDenom
public import TauCeti.GroupTheory.GroupAction.Orbit.Units
public import TauCeti.FieldTheory.RatFunc.RescaleEval
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Regularity and singular support of rational matrices

A matrix is regular at `t` when it belongs to `Set.matrix (regularSubring t)`. Entrywise
evaluation preserves subtraction and multiplication for matrices regular at `t`.

The singular support of an invertible matrix consists of the poles of its entries and those
of its inverse. A point is outside the support exactly when the matrix is regular there and
evaluates to an invertible matrix.

## Main results

* `TauCeti.RationalSpecialization.map_eval_sub_of_mem_matrix_regularSubring` and
  `TauCeti.RationalSpecialization.map_eval_mul_of_mem_matrix_regularSubring` give the evaluation
  laws for regular matrices.
* `Matrix.GeneralLinearGroup.finite_singularSupport` proves finiteness of the singular support.
* `TauCeti.RationalSpecialization.exists_forall_zpow_mul_notMem_union_singularSupport` and its
  family versions choose framing points whose full rescaling orbits avoid the singular supports.
-/

public noncomputable section

variable {K : Type*} [Field K]

namespace TauCeti

open Matrix

/-- Evaluating the entrywise rational quotient gives the frame wherever its scalar
denominator does not vanish. -/
theorem map_eval_div_eq_rationalFrame {T ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq K]
    {d m : ℕ} (p_c : Fin d → T → K) (P_c : Fin m → T → Matrix ι ι K) {s : T} {z : K}
    (hp : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0) :
    (Matrix.of fun i j ↦
      algebraMap (Polynomial K) (RatFunc K)
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s)) i j) /
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.ofFn d (fun k ↦ p_c k s))).map
        (RatFunc.eval (RingHom.id K) z) = rationalFrame p_c P_c z s := by
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, RingHom.eval_algebraMap_div_algebraMap _
    (by simpa only [Polynomial.eval₂_id] using hp)]
  simp only [Polynomial.eval₂_id, rationalFrame_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, div_eq_inv_mul]

end TauCeti

namespace TauCeti.RationalSpecialization

/-- A rescaled matrix `M.map (rescale q)` is regular at `t` iff `M` is regular at `q * t`. -/
@[simp]
theorem map_rescale_mem_matrix_regularSubring_iff {m n : Type*} (q : Kˣ) (t : K)
    (M : Matrix m n (RatFunc K)) :
    (M.map (TauCeti.RatFunc.rescale q)) ∈ (regularSubring t : Set _).matrix ↔
      M ∈ (regularSubring ((q : K) * t) : Set _).matrix := by
  constructor
  · intro h i j
    exact ((M i j).rescale_mem_regularSubring_iff q t).mp (h i j)
  · intro h i j
    exact ((M i j).rescale_mem_regularSubring_iff q t).mpr (h i j)

/-- Entrywise total evaluation of a rescaled matrix at `t` equals evaluation at `q * t`. -/
theorem map_eval_map_rescale {m n : Type*} (q : Kˣ) (t : K)
    (M : Matrix m n (RatFunc K)) :
    (M.map (TauCeti.RatFunc.rescale q)).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) * t)) := by
  rw [Matrix.map_map, TauCeti.RatFunc.eval_comp_rescale]

/-- Entrywise evaluation is subtractive on matrices regular at `t`. -/
theorem map_eval_sub_of_mem_matrix_regularSubring {m n : Type*} {t : K}
    {M N : Matrix m n (RatFunc K)}
    (hM : M ∈ (regularSubring t : Set _).matrix) (hN : N ∈ (regularSubring t : Set _).matrix) :
    (M - N).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) t) -
        N.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  ext i j
  exact eval_sub_of_mem_regularSubring (hM i j) (hN i j)

/-- Entrywise evaluation is multiplicative on matrices regular at `t`. -/
theorem map_eval_mul_of_mem_matrix_regularSubring {m k n : Type*} [Fintype k] {t : K}
    {M : Matrix m k (RatFunc K)} {N : Matrix k n (RatFunc K)}
    (hM : M ∈ (regularSubring t : Set _).matrix) (hN : N ∈ (regularSubring t : Set _).matrix) :
    (M * N).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) t) *
        N.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  obtain ⟨M₀, hM₀⟩ := Matrix.exists_map_subtype_val_eq hM
  obtain ⟨N₀, hN₀⟩ := Matrix.exists_map_subtype_val_eq hN
  have hM₀' : M₀.map (regularSubring t).subtype = M := by
    rw [Subring.coe_subtype]
    exact hM₀
  have hN₀' : N₀.map (regularSubring t).subtype = N := by
    rw [Subring.coe_subtype]
    exact hN₀
  rw [← hM₀', ← hN₀', ← Matrix.map_mul (f := (regularSubring t).subtype)]
  simp only [Matrix.map_map]
  rw [eval_comp_subtype_regularSubring]
  exact Matrix.map_mul (f := regularEval t) (L := M₀) (M := N₀)

end TauCeti.RationalSpecialization

open TauCeti.RationalSpecialization

namespace Matrix

/-- A finite matrix over `RatFunc K` fails to be regular at only finitely many points. -/
theorem finite_setOf_notMem_matrix_regularSubring {m n : Type*} [Finite m] [Finite n]
    (M : Matrix m n (RatFunc K)) :
    {t : K | ¬ M ∈ (regularSubring t : Set _).matrix}.Finite := by
  have heq : {t : K | ¬ M ∈ (regularSubring t : Set _).matrix} =
      ⋃ p : m × n, {t : K | M p.1 p.2 ∉ regularSubring t} := by
    ext t
    simp [Set.mem_matrix, not_forall]
  rw [heq]
  exact Set.finite_iUnion fun p ↦ _root_.RatFunc.finite_setOf_notMem_regularSubring (M p.1 p.2)

namespace GeneralLinearGroup

/-- The finite singular support of `A ∈ GL n (RatFunc K)`: points where `A` or `A⁻¹` has a
pole. -/
def singularSupport {n : Type*} [Fintype n] [DecidableEq n] (A : GL n (RatFunc K)) : Set K :=
  {t : K | ¬ A.val ∈ (regularSubring t : Set _).matrix ∨
    ¬ (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring t : Set _).matrix}

/-- Membership in `singularSupport A`: `A` or `A⁻¹` fails to be regular at `t`. -/
@[simp]
theorem mem_singularSupport {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∈ singularSupport A ↔
      ¬ A.val ∈ (regularSubring t : Set _).matrix ∨
        ¬ (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring t : Set _).matrix :=
  (Iff.rfl)

/-- An invertible rational matrix and its inverse have the same singular support. -/
@[simp]
theorem singularSupport_inv {n : Type*} [Fintype n] [DecidableEq n] (A : GL n (RatFunc K)) :
    singularSupport A⁻¹ = singularSupport A := by
  ext t
  simp [or_comm]

/-- A point lies outside `singularSupport A` iff both `A` and `A⁻¹` are regular there. -/
theorem notMem_singularSupport_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∉ singularSupport A ↔
      A.val ∈ (regularSubring t : Set _).matrix ∧
        (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring t : Set _).matrix := by
  simp [singularSupport, not_or]

/-- A point lies outside `singularSupport A` iff `A` is regular there and its evaluated matrix
is invertible. -/
theorem notMem_singularSupport_iff_isUnit_map_eval {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∉ singularSupport A ↔
      A.val ∈ (regularSubring t : Set _).matrix ∧
        IsUnit (A.val.map (_root_.RatFunc.eval (RingHom.id K) t)) := by
  have hrange : A ∈ Set.range (GeneralLinearGroup.map (regularSubring t).subtype) ↔
      A.val ∈ (regularSubring t : Set _).matrix ∧
        (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring t : Set _).matrix :=
    GeneralLinearGroup.mem_range_map_subtype_iff (regularSubring t)
  rw [notMem_singularSupport_iff, ← hrange]
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨fun i j ↦ (U.val i j).property, GeneralLinearGroup.map (regularEval t) U, ?_⟩
    ext i j
    simp only [GeneralLinearGroup.map_apply, Matrix.map_apply, Subring.coe_subtype,
      regularEval_apply]
  · rintro ⟨hA, hu⟩
    let A₀ : Matrix n n (regularSubring t) := fun i j ↦ ⟨A.val i j, hA i j⟩
    have hmap : A₀.map (regularEval t) = A.val.map (_root_.RatFunc.eval (RingHom.id K) t) := by
      ext i j
      rw [Matrix.map_apply, Matrix.map_apply, regularEval_apply]
    let := IsLocalHom.of_surjective (regularEval t) (regularEval_surjective t)
    rw [← hmap] at hu
    obtain ⟨U, hU⟩ := (Matrix.isUnit_map_iff (regularEval t) A₀).mp hu
    have hmapA : GeneralLinearGroup.map (regularSubring t).subtype U = A :=
      Units.ext (Matrix.ext fun i j ↦ by
        simp only [GeneralLinearGroup.map_apply, hU, Subring.coe_subtype, A₀])
    exact ⟨U, hmapA⟩

/-- The singular support of an invertible rational matrix is finite. -/
theorem finite_singularSupport {n : Type*} [Fintype n] [DecidableEq n]
    (A : GL n (RatFunc K)) : (singularSupport A).Finite :=
  (finite_setOf_notMem_matrix_regularSubring A.val).union
    (finite_setOf_notMem_matrix_regularSubring (A⁻¹ : GL n (RatFunc K)).val)

end GeneralLinearGroup

end Matrix

namespace TauCeti.RationalSpecialization

open Matrix Matrix.GeneralLinearGroup

/-- When `Kˣ ⧸ Subgroup.zpowers q` is infinite, there is a basepoint whose full `q^ℤ`-orbit
avoids the singular supports of any two invertible rational systems. -/
theorem exists_forall_zpow_mul_notMem_union_singularSupport {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (q : Kˣ) [Infinite (Kˣ ⧸ Subgroup.zpowers q)] (A : GL n (RatFunc K)) (B : GL m (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ singularSupport A ∪ singularSupport B :=
  Units.exists_forall_zpow_mul_notMem_of_finite q
    ((finite_singularSupport A).union (finite_singularSupport B))

/-- When `Kˣ ⧸ Subgroup.zpowers q` is infinite, there is a basepoint whose full `q^ℤ`-orbit
avoids the singular supports of any finite family of invertible rational systems. -/
theorem exists_forall_zpow_mul_notMem_iUnion_singularSupport {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] (q : Kˣ) [Infinite (Kˣ ⧸ Subgroup.zpowers q)]
    (A : ι → GL n (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ ⋃ i, singularSupport (A i) :=
  Units.exists_forall_zpow_mul_notMem_of_finite q
    (Set.finite_iUnion fun i ↦ finite_singularSupport (A i))

/-- Over an uncountable field `K`, there is a basepoint whose full `q^ℤ`-orbit avoids the
singular supports of any countable family of invertible rational systems. -/
theorem exists_forall_zpow_mul_notMem_iUnion_singularSupport_of_countable {ι n : Type*}
    [Countable ι] [Fintype n] [DecidableEq n] (q : Kˣ) [Uncountable K] (A : ι → GL n (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ ⋃ i, singularSupport (A i) :=
  Units.exists_forall_zpow_mul_notMem_of_countable q
    (Set.countable_iUnion fun i ↦ (finite_singularSupport (A i)).countable)

end TauCeti.RationalSpecialization
