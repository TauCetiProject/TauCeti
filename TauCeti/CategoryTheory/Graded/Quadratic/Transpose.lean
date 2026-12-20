/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Orthogonal

/-!
# Transposed multiplication and the dual relations

Given degree-two multiplication, transpose it into the reversed square using
the ordered pairing. Its image over a field consists precisely of the dual relations.
The kernel detects the part of degree two missed by products of arrows. In particular
one can read off generation in degree two without assuming quadraticity.
-/

public section

open TensorProduct Module

namespace TauCeti.Quadratic

noncomputable section

section Semiring

variable {R : Type*} [CommSemiring R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
  {i j : ι} {P : Type*} [AddCommMonoid P] [Module R P]
  (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P)
  [∀ x, Module.Finite R (V x j)] [∀ x, Projective R (V x j)]
  (h : {x | Nontrivial (V x j ⊗[R] V i x)}.Finite)

/-- Transpose multiplication against the ordered pairing. -/
def transpose : Dual R P →ₗ[R] Square R (reverseDual R V) j i :=
  (pairingEquiv h).symm.toLinearMap ∘ₗ (lift m).dualMap

@[simp]
theorem pairing_transpose (φ : Dual R P) :
    pairing R V i j (transpose m h φ) = φ ∘ₗ lift m := by
  rw [← pairingEquiv_apply h, transpose, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rfl

theorem pairing_transpose_path (φ : Dual R P) (x : ι) (a : V x j) (b : V i x) :
    pairing R V i j (transpose m h φ) (path R x a b) = φ (m x a b) := by
  simp

theorem transpose_eq_iff (φ : Dual R P) (z : Square R (reverseDual R V) j i) :
    transpose m h φ = z ↔
      ∀ x (a : V x j) (b : V i x), φ (m x a b) = pairing R V i j z (path R x a b) := by
  constructor
  · rintro rfl x a b
    simp
  · intro e
    apply pairing_injective
    apply path_ext
    intro x a b
    simp [e]

theorem ker_transpose :
    LinearMap.ker (transpose m h) = (LinearMap.range (lift m)).dualAnnihilator := by
  rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  ext φ
  rw [LinearMap.mem_ker, LinearMap.mem_ker, transpose, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, EmbeddingLike.map_eq_zero_iff]

theorem range_transpose_le_orthogonal :
    LinearMap.range (transpose m h) ≤ orthogonal (relations m) := by
  rintro _ ⟨φ, rfl⟩
  apply (mem_orthogonal_iff _ _).2
  intro t ht
  rw [pairing_transpose, LinearMap.comp_apply, (mem_relations_iff m _).1 ht, map_zero]

end Semiring

section Field

variable {k : Type*} [Field k] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  {i j : ι} {P : Type*} [AddCommGroup P] [Module k P]
  (m : ∀ x, V x j →ₗ[k] V i x →ₗ[k] P)

/-- A dual relation is represented on all composable pairs by one functional
on the degree-two target, even without finite support or finite dimensions. -/
theorem mem_orthogonal_relations_iff (z : Square k (reverseDual k V) j i) :
    z ∈ orthogonal (relations m) ↔
      ∃ φ : Dual k P, ∀ x (a : V x j) (b : V i x),
        φ (m x a b) = pairing k V i j z (path k x a b) := by
  rw [orthogonal_relations, Submodule.mem_comap, LinearMap.mem_range]
  refine exists_congr fun φ => ⟨fun e x a b => ?_, fun e => ?_⟩
  · rw [← e, LinearMap.dualMap_apply, lift_path]
  · apply path_ext
    intro x a b
    rw [LinearMap.dualMap_apply, lift_path, e]

variable [∀ x, FiniteDimensional k (V x j)]
  (h : {x | Nontrivial (V x j ⊗[k] V i x)}.Finite)

theorem range_transpose :
    LinearMap.range (transpose m h) = orthogonal (relations m) := by
  ext z
  simp only [LinearMap.mem_range, transpose_eq_iff, mem_orthogonal_relations_iff]

theorem transpose_injective_iff :
    Function.Injective (transpose m h) ↔ Function.Surjective (lift m) := by
  rw [← LinearMap.ker_eq_bot, ker_transpose, Submodule.dualAnnihilator_eq_bot_iff,
    LinearMap.range_eq_top]

end Field

end

end TauCeti.Quadratic
