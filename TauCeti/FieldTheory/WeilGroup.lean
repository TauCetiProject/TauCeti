/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# The Weil group of a field over a finite field

Let `k` be a finite field with `q` elements and `F` a field over `k`, for instance the function
field of a curve over `k`. The **Weil group** `TauCeti.weilGroup k F E` of `F` in an extension `E`,
usually a separable or algebraic closure, consists of the automorphisms of `E` over `F` that act on
the constants of `E`, the elements algebraic over `k`, as an integer power of the Frobenius
`x ↦ x ^ q`.

The degree is normalized by the geometric Frobenius: an automorphism of degree `n` acts on the
constants as the `(-n)`-th power of `x ↦ x ^ q`. This is opposite to the arithmetic normalization of
the degree `TauCeti.ClassFieldTheory.weilDegree` of the Weil group of a local field. The group `ℤ`
is written multiplicatively.

## Main definitions

* `TauCeti.HasWeilDegree`: an automorphism has a given Weil degree.
* `TauCeti.weilGroup`: the Weil group.
* `TauCeti.weilGroup.degree`: the degree map, if `E` has infinitely many constants.

## Main results

* `TauCeti.HasWeilDegree.unique`: the degree is unique if `E` has infinitely many constants.
* `TauCeti.weilGroup.mem_ker_degree_iff`: the kernel of the degree map consists of the automorphisms
  that fix the constants.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and `L`-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 1979, Section 1.
-/

public section

namespace TauCeti

variable (k : Type*) [Field k] [Fintype k] {F E : Type*} [Field F] [Field E] [Algebra F E]
  [Algebra k E]

/-- An automorphism `τ` of `E` over `F` **has Weil degree** `n` over the finite field `k` if it acts
on the elements of `E` algebraic over `k` as the `n`-th power of the geometric Frobenius, that is,
as the `(-n)`-th power of `x ↦ x ^ q`, for `q` the number of elements of `k`. -/
def HasWeilDegree (τ : E ≃ₐ[F] E) (n : Multiplicative ℤ) : Prop :=
  ∀ c : algebraicClosure k E, τ c =
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^ (-n.toAdd)) c

variable {k} {σ τ : E ≃ₐ[F] E} {m n : Multiplicative ℤ}

theorem hasWeilDegree_def : HasWeilDegree k τ n ↔ ∀ c : algebraicClosure k E, τ c =
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^ (-n.toAdd)) c := Iff.rfl

/-- An automorphism has Weil degree `0` if and only if it fixes the constants. -/
theorem hasWeilDegree_one_iff : HasWeilDegree k τ 1 ↔ ∀ c : algebraicClosure k E, τ c = c := by
  simp [hasWeilDegree_def]

/-- The identity has Weil degree `0`. -/
theorem HasWeilDegree.one : HasWeilDegree k (1 : E ≃ₐ[F] E) 1 := fun c ↦ by simp

/-- Weil degrees add under composition. -/
theorem HasWeilDegree.mul (hσ : HasWeilDegree k σ m) (hτ : HasWeilDegree k τ n) :
    HasWeilDegree k (σ * τ) (m * n) := fun c ↦ by
  rw [AlgEquiv.mul_apply, hτ, hσ, ← AlgEquiv.mul_apply, ← zpow_add, toAdd_mul, neg_add]

/-- The inverse has the opposite Weil degree. -/
theorem HasWeilDegree.inv (hτ : HasWeilDegree k τ n) : HasWeilDegree k τ⁻¹ n⁻¹ := fun c ↦
  τ.injective <| by
    rw [hτ, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, ← zpow_add, toAdd_inv,
      add_neg_cancel, zpow_zero, AlgEquiv.one_apply, AlgEquiv.one_apply]

/-- The Weil degree is unique if `E` has infinitely many constants. -/
theorem HasWeilDegree.unique [Infinite (algebraicClosure k E)] (hm : HasWeilDegree k τ m)
    (hn : HasWeilDegree k τ n) : m = n :=
  Multiplicative.toAdd.injective <| neg_injective <| FiniteField.eq_of_forall_zpow_apply_eq
    (f := RingHom.id (algebraicClosure k E)) Function.injective_id
    (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k (algebraicClosure k E)) Fintype.one_lt_card
    fun c ↦ Subtype.ext ((hm c).symm.trans (hn c))

variable (k F E) in
/-- **The Weil group** of a field `F` over the finite field `k`, in the extension `E` of `F`: the
automorphisms of `E` over `F` that act on the elements of `E` algebraic over `k` as an integer power
of the Frobenius `x ↦ x ^ q`. The usual case is that of the function field `F` of a curve over `k`
and a separable or algebraic closure `E` of `F`. -/
def weilGroup : Subgroup (E ≃ₐ[F] E) where
  carrier := {τ | ∃ n, HasWeilDegree k τ n}
  one_mem' := ⟨1, .one⟩
  mul_mem' := fun ⟨_, hm⟩ ⟨_, hn⟩ ↦ ⟨_, hm.mul hn⟩
  inv_mem' := fun ⟨_, hn⟩ ↦ ⟨_, hn.inv⟩

theorem mem_weilGroup_iff : τ ∈ weilGroup k F E ↔ ∃ n, HasWeilDegree k τ n := Iff.rfl

theorem HasWeilDegree.mem_weilGroup (h : HasWeilDegree k τ n) : τ ∈ weilGroup k F E := ⟨n, h⟩

namespace weilGroup

variable [Infinite (algebraicClosure k E)]

variable (k F E) in
/-- **The degree map** of the Weil group, normalized so that elements acting on the constants as the
geometric Frobenius, the inverse of `x ↦ x ^ q`, have degree `1`. -/
noncomputable def degree : weilGroup k F E →* Multiplicative ℤ where
  toFun τ := (mem_weilGroup_iff.1 τ.property).choose
  map_one' := (mem_weilGroup_iff.1 (one_mem _)).choose_spec.unique .one
  map_mul' σ τ := (mem_weilGroup_iff.1 (σ * τ).property).choose_spec.unique <|
    (mem_weilGroup_iff.1 σ.property).choose_spec.mul (mem_weilGroup_iff.1 τ.property).choose_spec

/-- An element of the Weil group has its degree as Weil degree. -/
theorem hasWeilDegree_degree (τ : weilGroup k F E) :
    HasWeilDegree k (τ : E ≃ₐ[F] E) (degree k F E τ) :=
  (mem_weilGroup_iff.1 τ.property).choose_spec

theorem degree_eq_iff {τ : weilGroup k F E} :
    degree k F E τ = n ↔ HasWeilDegree k (τ : E ≃ₐ[F] E) n :=
  ⟨fun h ↦ h ▸ hasWeilDegree_degree τ, (hasWeilDegree_degree τ).unique⟩

/-- The kernel of the degree map consists of the automorphisms fixing the constants. -/
theorem mem_ker_degree_iff {τ : weilGroup k F E} :
    τ ∈ (degree k F E).ker ↔ ∀ c : algebraicClosure k E, (τ : E ≃ₐ[F] E) c = c := by
  rw [MonoidHom.mem_ker, degree_eq_iff, hasWeilDegree_one_iff]

end weilGroup

end TauCeti
