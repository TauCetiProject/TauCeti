/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.RingTheory.Commutativity.CentralPower
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Tests: a noncommutative ring in which every square is central

Over a commutative ring `k`, let `T` be the `k`-algebra of upper triangular `3 × 3` matrices with
equal diagonal entries, that is, the matrices `a • 1 + N` with `a : k` and `N` strictly upper
triangular. This file shows that `T` limits the commutativity theorems for rings with central
powers in `TauCeti.RingTheory.Commutativity.CentralPower`.

* When `k` has characteristic `2`, every square `x ^ 2` is central in `T`, and so is every fourth
  power.
* When `k` is nontrivial, `T` is not commutative: the matrix units `E₀₁` and `E₁₂` do not
  commute.
* The Jacobson radical of `T` contains the strictly upper triangular matrices, and is equal to
  them when the Jacobson radical of `k` is zero, for instance when `k` is a field. So Kaplansky's
  theorem `TauCeti.mul_comm_of_jacobson_eq_bot_of_pow_mem_center` needs its hypothesis on the
  radical.
* The commutator ideal of `T` consists of the multiples `c • E₀₂` of a single matrix unit, and
  every element of it squares to zero. When `k` has characteristic `2`, `T` satisfies the
  hypothesis of Herstein's theorem `TauCeti.exists_powSucc_eq_zero_of_mem_span_commutator`, since
  every square is central, but is not commutative. So the conclusion of that theorem, that the
  commutator ideal is nil, cannot be strengthened to commutativity.

Over `k = ZMod 2` the ring `T` has `16` elements.

## References

* I. Kaplansky, A theorem on division rings, *Canad. J. Math.* 3 (1951), 290–292,
  doi:10.4153/CJM-1951-033-7: the semisimple case, p. 291.
* I. N. Herstein, A theorem on rings, *Canad. J. Math.* 5 (1953), 238–241,
  doi:10.4153/CJM-1953-025-6: Theorem 4, p. 240.
-/

public section

open Matrix

namespace TauCeti.CentralPowerChecks

variable (k : Type*)

/-- The `k`-subalgebra of the upper triangular `3 × 3` matrices over `k` with equal diagonal
entries. -/
def upperTriangularEqualDiag [CommSemiring k] : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0}
  mul_mem' := by
    rintro A B ⟨hA₁, hA₂, hA₃, hA₄, hA₅⟩ ⟨hB₁, hB₂, hB₃, hB₄, hB₅⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, *]
  add_mem' := by
    rintro A B ⟨hA₁, hA₂, hA₃, hA₄, hA₅⟩ ⟨hB₁, hB₂, hB₃, hB₄, hB₅⟩
    simp [*]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- The algebra of upper triangular `3 × 3` matrices with equal diagonal entries. -/
local notation "T" => upperTriangularEqualDiag k

variable {k}

section CommSemiring

variable [CommSemiring k]

@[simp]
theorem mem_upperTriangularEqualDiag {M : Matrix (Fin 3) (Fin 3) k} :
    M ∈ T ↔ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 :=
  Iff.rfl

/-- An element of `T` is determined by its four entries `x 0 0`, `x 0 1`, `x 0 2` and `x 1 2`. -/
theorem coe_eq_entries (x : T) :
    (x : Matrix (Fin 3) (Fin 3) k) =
      !![x.val 0 0, x.val 0 1, x.val 0 2; 0, x.val 0 0, x.val 1 2; 0, 0, x.val 0 0] := by
  obtain ⟨M, h₁, h₂, h₃, h₄, h₅⟩ := x
  simpa only [h₁, h₂, h₃, h₄, h₅] using Matrix.eta_fin_three M

/-- The matrix unit `E₀₁`, as an element of `T`. -/
private def e₀₁ : T := ⟨single 0 1 1, by simp⟩

/-- The matrix unit `E₁₂`, as an element of `T`. -/
private def e₁₂ : T := ⟨single 1 2 1, by simp⟩

@[simp]
private theorem coe_e₀₁ : ((e₀₁ : T) : Matrix (Fin 3) (Fin 3) k) = single 0 1 1 := (rfl)

@[simp]
private theorem coe_e₁₂ : ((e₁₂ : T) : Matrix (Fin 3) (Fin 3) k) = single 1 2 1 := (rfl)

/-- Over a nontrivial ring `k`, the ring `T` is not commutative: the product `E₀₁ * E₁₂` of matrix
units is the nonzero matrix unit `E₀₂`, while `E₁₂ * E₀₁ = 0`. -/
theorem not_forall_mul_comm [Nontrivial k] : ¬ ∀ x y : T, x * y = y * x := fun h ↦ by
  have := congrFun₂ congr(Subtype.val $(h e₀₁ e₁₂)) 0 2
  simp at this

/-- The elements of `T` are upper triangular matrices. -/
private theorem upperTriangularEqualDiag_le_blockTriangularSubalgebra :
    T ≤ blockTriangularSubalgebra k k (id : Fin 3 → Fin 3) := by
  rintro M ⟨h₁, h₂, h₃, -, -⟩ i j hji
  fin_cases i <;> fin_cases j <;> simp_all

variable (k) in
/-- The common diagonal entry of an element of `T`, as a `k`-algebra homomorphism `T → k`. -/
def diagEntry : T →ₐ[k] k :=
  (upperTriangularDiagAlgHom k k (Fin 3) 0).comp
    (Subalgebra.inclusion upperTriangularEqualDiag_le_blockTriangularSubalgebra)

@[simp]
theorem diagEntry_apply (x : T) : diagEntry k x = x.val 0 0 := by
  simp [diagEntry]

/-- An element of `T` with zero diagonal is nilpotent: its cube vanishes. -/
theorem pow_three_eq_zero_of_diagEntry_eq_zero {x : T} (hx : diagEntry k x = 0) : x ^ 3 = 0 := by
  rw [diagEntry_apply] at hx
  obtain ⟨-, -, -, h₁, h₂⟩ := x.property
  apply Subtype.ext
  simpa using Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
    (mem_blockTriangularSubalgebra.mp
      (upperTriangularEqualDiag_le_blockTriangularSubalgebra x.property))
    (by simp [Fin.forall_fin_succ, *])

/-- The number of elements of `T` is the fourth power of that of `k`: an element is determined by
its diagonal entry and its three entries above the diagonal. -/
theorem card_upperTriangularEqualDiag : Nat.card T = Nat.card k ^ 4 := by
  let e : T ≃ (Fin 4 → k) :=
    { toFun x := ![x.val 0 0, x.val 0 1, x.val 0 2, x.val 1 2]
      invFun v := ⟨!![v 0, v 1, v 2; 0, v 0, v 3; 0, 0, v 0], by simp⟩
      left_inv x := Subtype.ext <| by simpa using (coe_eq_entries x).symm
      right_inv v := by ext i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

end CommSemiring

section CommRing

variable [CommRing k]

/-- The commutator of two elements of `T` is a multiple of the matrix unit `E₀₂`. -/
theorem coe_mul_sub_mul (x y : T) :
    ((x * y - y * x : T) : Matrix (Fin 3) (Fin 3) k) =
      single 0 2 (x.val 0 1 * y.val 1 2 - y.val 0 1 * x.val 1 2) := by
  push_cast
  rw [coe_eq_entries x, coe_eq_entries y]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- In characteristic `2`, every square in `T` is central. -/
theorem sq_mem_center [CharP k 2] (x : T) : x ^ 2 ∈ Subring.center T := by
  rw [Subring.mem_center_iff]
  intro y
  refine sub_eq_zero.mp (Subtype.ext ?_)
  -- By `coe_mul_sub_mul`, the commutator only involves the entries `0 1` and `1 2` of `x ^ 2`,
  -- which are `2 * x₀₀ * x₀₁` and `2 * x₀₀ * x₁₂`, so vanish in characteristic `2`.
  have hx : (x ^ 2 : T).val 0 1 = 0 ∧ (x ^ 2 : T).val 1 2 = 0 := by
    rw [Subalgebra.coe_pow, pow_two, coe_eq_entries x]
    simp [mul_comm _ (x.val 0 0), CharTwo.add_self_eq_zero]
  rw [coe_mul_sub_mul y (x ^ 2), hx.1, hx.2]
  simp

/-- The strictly upper triangular matrices lie in the Jacobson radical of `T`. -/
theorem ker_diagEntry_le_jacobson :
    RingHom.ker (diagEntry k : T →+* k) ≤ Ring.jacobson T := fun x hx ↦
  TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    have hx : diagEntry k x = 0 := RingHom.mem_ker.mp hx
    ⟨3, pow_three_eq_zero_of_diagEntry_eq_zero (by rw [map_mul, hx, mul_zero])⟩

/-- The Jacobson radical of `T` is the preimage of that of `k` under the diagonal entry. -/
theorem comap_jacobson_diagEntry :
    (Ring.jacobson k).comap (diagEntry k : T →+* k) = Ring.jacobson T :=
  TauCeti.Ring.comap_jacobson_of_ker_le (diagEntry k).augmentation_surjective
    ker_diagEntry_le_jacobson

/-- If the Jacobson radical of `k` is zero, for instance if `k` is a field, then the Jacobson
radical of `T` is the ideal of strictly upper triangular matrices, the kernel of the diagonal
entry. -/
theorem jacobson_eq_ker_diagEntry (hk : Ring.jacobson k = ⊥) :
    Ring.jacobson T = RingHom.ker (diagEntry k : T →+* k) := by
  rw [← comap_jacobson_diagEntry, hk, RingHom.ker_eq_comap_bot]

/-- Over a nontrivial ring `k`, the Jacobson radical of `T` is not zero: it contains `E₀₁`. -/
theorem jacobson_ne_bot [Nontrivial k] : Ring.jacobson T ≠ ⊥ := by
  intro h
  have h₀₁ : e₀₁ ∈ Ring.jacobson T := ker_diagEntry_le_jacobson (by simp [RingHom.mem_ker])
  rw [h, Submodule.mem_bot] at h₀₁
  have := congrFun₂ congr(Subtype.val $h₀₁) 0 1
  simp at this

/-- The two-sided ideal of `T` generated by the commutators `x * y - y * x` consists of the
multiples of the corner matrix unit `E₀₂`. -/
theorem mem_span_commutator_iff {x : T} :
    x ∈ TwoSidedIdeal.span {z : T | ∃ a b : T, z = a * b - b * a} ↔
      ∃ c : k, (x : Matrix (Fin 3) (Fin 3) k) = single 0 2 c := by
  constructor
  · -- Every element of the commutator ideal has only its corner entry nonzero.
    intro hx
    obtain ⟨hx₁, hx₂, hx₃⟩ : x.val 0 0 = 0 ∧ x.val 0 1 = 0 ∧ x.val 1 2 = 0 := by
      induction hx using TwoSidedIdeal.span_induction with
      | mem _ h =>
        obtain ⟨a, b, rfl⟩ := h
        rw [coe_mul_sub_mul]
        simp
      | zero => simp
      | add _ _ _ _ hx hy => simp [hx, hy]
      | neg _ _ hx => simp [hx]
      | left_absorb a y _ hy =>
        obtain ⟨hy₁, hy₂, hy₃⟩ := hy
        simp only [Subalgebra.coe_mul]
        rw [coe_eq_entries a, coe_eq_entries y]
        simp [hy₁, hy₂, hy₃]
      | right_absorb b y _ hy =>
        obtain ⟨hy₁, hy₂, hy₃⟩ := hy
        simp only [Subalgebra.coe_mul]
        rw [coe_eq_entries y, coe_eq_entries b]
        simp [hy₁, hy₂, hy₃]
    refine ⟨x.val 0 2, ?_⟩
    conv_lhs => rw [coe_eq_entries x]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx₁, hx₂, hx₃]
  · rintro ⟨c, hc⟩
    refine TwoSidedIdeal.subset_span ⟨c • e₀₁, e₁₂, Subtype.ext ?_⟩
    rw [hc, coe_mul_sub_mul]
    simp

/-- Every element of the commutator ideal of `T` squares to zero. -/
theorem mul_self_eq_zero_of_mem_span_commutator {x : T}
    (hx : x ∈ TwoSidedIdeal.span {z : T | ∃ a b : T, z = a * b - b * a}) : x * x = 0 := by
  obtain ⟨c, hc⟩ := mem_span_commutator_iff.mp hx
  apply Subtype.ext
  rw [Subalgebra.coe_mul, hc]
  simp

end CommRing

/-! ### The ring of order `16` -/

/-- Over `ZMod 2` the ring `T` has `16` elements. -/
theorem card_upperTriangularEqualDiag_zmod_two :
    Nat.card (upperTriangularEqualDiag (ZMod 2)) = 16 := by
  rw [card_upperTriangularEqualDiag, Nat.card_zmod]
  rfl

/-- Kaplansky's theorem `TauCeti.mul_comm_of_jacobson_eq_bot_of_pow_mem_center` needs its
hypothesis on the Jacobson radical: over `ZMod 2`, every element of `T` has a central positive
power, but `T` is not commutative. -/
example : (∀ x : upperTriangularEqualDiag (ZMod 2), ∃ n ≥ 1, x ^ n ∈ Subring.center _) ∧
    ¬ ∀ x y : upperTriangularEqualDiag (ZMod 2), x * y = y * x :=
  ⟨fun x ↦ ⟨2, one_le_two, sq_mem_center x⟩, not_forall_mul_comm⟩

/-- The conclusion of Herstein's theorem `TauCeti.exists_powSucc_eq_zero_of_mem_span_commutator`
cannot be strengthened to commutativity: over `ZMod 2`, every element of `T` has a central positive
power `powSucc x 1 = x ^ 2`, and the commutator ideal is nil, but `T` is not commutative. -/
example : (∀ x : upperTriangularEqualDiag (ZMod 2), ∃ n, powSucc x n ∈ Set.center _) ∧
    (∀ x ∈ TwoSidedIdeal.span
      {z : upperTriangularEqualDiag (ZMod 2) | ∃ a b, z = a * b - b * a}, x * x = 0) ∧
    ¬ ∀ x y : upperTriangularEqualDiag (ZMod 2), x * y = y * x :=
  ⟨fun x ↦ ⟨1, by rw [powSucc_eq_pow]; exact sq_mem_center x⟩,
    fun _ ↦ mul_self_eq_zero_of_mem_span_commutator, not_forall_mul_comm⟩

end TauCeti.CentralPowerChecks
