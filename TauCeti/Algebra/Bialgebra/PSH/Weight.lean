/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.PSH.Adjoint
import TauCeti.LinearAlgebra.Basis.Mul
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Map

/-!
# The multigrading of a PSH-algebra by its primitive basis elements

Let `H` be a PSH-algebra with distinguished basis `Ω`, and let `𝒞 ⊆ Ω` be the set of primitive
basis elements. The products of elements of `𝒞` are indexed by the finite multisets on `𝒞`. By the
Heisenberg relations two such products with different index multisets are orthogonal, and by
positivity they then have disjoint supports in `Ω`. As every basis element occurs in one of them,
this attaches to each `α ∈ Ω` a multiset `P.weight α` of primitive basis elements, the unique one
whose product contains `α`. The weight refines the degree and is additive: if `γ` occurs in
`α * β`, then `weight γ = weight α + weight β`. This is Zelevinsky's grading of `H` by the finitely
supported functions `𝒞 → ℕ`, here written as multisets.

Products of primitive elements need a commutative multiplication, so from the monomials on we work
over a `CommSemiring H`. This is no restriction, because every PSH-algebra is commutative
(`TauCeti.PSHAlgebra.mul_comm`).

## Main declarations

* `TauCeti.PSHAlgebra.primitiveMonomial`: the product of a multiset of primitive basis elements.
* `TauCeti.PSHAlgebra.adjoint_primitiveMonomial`: `ρ*` acts on monomials as `∂/∂ρ`.
* `TauCeti.PSHAlgebra.inner_primitiveMonomial_of_ne`: different monomials are orthogonal.
* `TauCeti.PSHAlgebra.weight`: the multiset of primitive basis elements attached to a basis element,
  characterized by `TauCeti.PSHAlgebra.repr_primitiveMonomial_ne_zero_iff`.
* `TauCeti.PSHAlgebra.weight_eq_add_of_repr_mul_ne_zero`: the weight is additive.
* `TauCeti.PSHAlgebra.mem_weight_iff`: `ρ` occurs in the weight of `α` exactly when `ρ* α ≠ 0`.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, §3.2.
-/

public section

namespace TauCeti

namespace PSHAlgebra

variable {H Ω : Type*} [CommSemiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-! ### Monomials in the primitive basis elements -/

/-- The product in `H` of a multiset of primitive basis elements. -/
noncomputable def primitiveMonomial (M : Multiset P.primitives) : H :=
  (M.map fun ρ : P.primitives => P.basis ρ).prod

@[simp]
theorem primitiveMonomial_zero : P.primitiveMonomial 0 = 1 := by
  simp [primitiveMonomial]

@[simp]
theorem primitiveMonomial_cons (ρ : P.primitives) (M : Multiset P.primitives) :
    P.primitiveMonomial (ρ ::ₘ M) = P.basis ρ * P.primitiveMonomial M := by
  simp [primitiveMonomial]

@[simp]
theorem primitiveMonomial_singleton (ρ : P.primitives) :
    P.primitiveMonomial {ρ} = P.basis ρ := by
  simp [primitiveMonomial]

theorem primitiveMonomial_add (M N : Multiset P.primitives) :
    P.primitiveMonomial (M + N) = P.primitiveMonomial M * P.primitiveMonomial N := by
  simp [primitiveMonomial]

@[simp]
theorem primitiveMonomial_replicate (n : ℕ) (ρ : P.primitives) :
    P.primitiveMonomial (Multiset.replicate n ρ) = P.basis ρ ^ n := by
  simp [primitiveMonomial]

/-- Monomials in the primitive basis elements have nonnegative coordinates. -/
theorem repr_primitiveMonomial_nonneg (M : Multiset P.primitives) (α : Ω) :
    0 ≤ P.basis.repr (P.primitiveMonomial M) α := by
  induction M using Multiset.induction_on generalizing α with
  | empty =>
    rw [primitiveMonomial_zero, ← P.basis_one]
    exact P.basis.repr_self_nonneg _ α
  | cons ρ M ih =>
    rw [primitiveMonomial_cons]
    exact P.basis.repr_mul_nonneg P.mul_repr_nonneg (P.basis.repr_self_nonneg ρ) ih α

/-- For a primitive basis element `ρ`, the operator `ρ*` acts on monomials in the primitive basis
elements as the partial derivative with respect to `ρ`. -/
theorem adjoint_primitiveMonomial [DecidableEq P.primitives] (ρ : P.primitives)
    (M : Multiset P.primitives) :
    P.adjoint (P.basis ρ) (P.primitiveMonomial M) =
      M.count ρ • P.primitiveMonomial (M.erase ρ) := by
  induction M using Multiset.induction_on with
  | empty => simp [(P.isPrimitiveElem_basis ρ).counit_eq_zero]
  | cons σ M ih =>
    rw [primitiveMonomial_cons]
    rcases eq_or_ne ρ σ with rfl | hne
    · rw [P.adjoint_basis_basis_mul_self (P.isPrimitiveElem_basis ρ), ih, Multiset.count_cons_self,
        Multiset.erase_cons_head, succ_nsmul, mul_smul_comm]
      by_cases hρ : ρ ∈ M
      · rw [← primitiveMonomial_cons, Multiset.cons_erase hρ]
      · simp [Multiset.count_eq_zero_of_notMem hρ]
    · rw [P.adjoint_basis_basis_mul_of_ne (P.isPrimitiveElem_basis ρ) (P.isPrimitiveElem_basis σ)
        (Subtype.coe_ne_coe.2 hne), ih, Multiset.count_cons_of_ne hne,
        Multiset.erase_cons_tail _ hne.symm, primitiveMonomial_cons, mul_smul_comm]

/-- Different monomials in the primitive basis elements are orthogonal. -/
theorem inner_primitiveMonomial_of_ne {M N : Multiset P.primitives} (h : M ≠ N) :
    P.inner (P.primitiveMonomial M) (P.primitiveMonomial N) = 0 := by
  classical
  induction M using Multiset.induction_on generalizing N with
  | empty =>
    obtain ⟨ρ, hρ⟩ := Multiset.exists_mem_of_ne_zero h.symm
    obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hρ
    simp [inner_one_left, Bialgebra.counit_mul, (P.isPrimitiveElem_basis ρ).counit_eq_zero]
  | cons ρ M ih =>
    rw [primitiveMonomial_cons, P.inner_comm, ← inner_adjoint, adjoint_primitiveMonomial,
      P.inner_comm, map_nsmul]
    by_cases hρ : ρ ∈ N
    · rw [ih fun hM => h (by rw [hM, Multiset.cons_erase hρ]), smul_zero]
    · rw [Multiset.count_eq_zero_of_notMem hρ, zero_smul]

/-! ### The weight of a basis element -/

/-- Every basis element occurs in a monomial in the primitive basis elements. -/
theorem exists_repr_primitiveMonomial_ne_zero (α : Ω) :
    ∃ M, P.basis.repr (P.primitiveMonomial M) α ≠ 0 := by
  induction hN : P.deg α using Nat.strong_induction_on generalizing α with
  | _ N ih =>
  rcases eq_or_ne α P.one with rfl | hα
  · exact ⟨0, by simp⟩
  obtain ⟨ρ, hρ, hρα⟩ := P.exists_isPrimitiveElem_adjoint_basis_ne_zero (P.deg_pos_iff.2 hα)
  obtain ⟨δ, hδ⟩ := P.adjoint_apply_basis_ne_zero_iff.1 hρα
  have hdeg := P.deg_eq_add_of_repr_mul_ne_zero hδ
  replace hρ := P.mem_primitives.2 hρ
  have hρ0 : 0 < P.deg ρ := P.deg_primitives_pos ⟨ρ, hρ⟩
  obtain ⟨M, hM⟩ := ih (P.deg δ) (by omega) δ rfl
  refine ⟨⟨ρ, hρ⟩ ::ₘ M, ?_⟩
  rw [primitiveMonomial_cons]
  exact P.basis.repr_mul_ne_zero P.mul_repr_nonneg (P.basis.repr_self_nonneg ρ)
    (P.repr_primitiveMonomial_nonneg M) (i := ρ) (by simp) hM hδ

/-- The weight of a basis element `α`: the multiset of primitive basis elements whose product
contains `α`. It is unique by `repr_primitiveMonomial_ne_zero_iff`. -/
noncomputable def weight (α : Ω) : Multiset P.primitives :=
  (P.exists_repr_primitiveMonomial_ne_zero α).choose

/-- A basis element occurs in exactly one monomial in the primitive basis elements, the one indexed
by its weight. -/
theorem repr_primitiveMonomial_ne_zero_iff {M : Multiset P.primitives} {α : Ω} :
    P.basis.repr (P.primitiveMonomial M) α ≠ 0 ↔ P.weight α = M := by
  have hα := (P.exists_repr_primitiveMonomial_ne_zero α).choose_spec
  refine ⟨fun h => ?_, fun h => h ▸ hα⟩
  by_contra hne
  refine (P.inner_pos (P.repr_primitiveMonomial_nonneg _) (P.repr_primitiveMonomial_nonneg _)
    ((P.repr_primitiveMonomial_nonneg _ α).lt_of_ne' hα)
    ((P.repr_primitiveMonomial_nonneg M α).lt_of_ne' h)).ne'
    (P.inner_primitiveMonomial_of_ne hne)

theorem repr_primitiveMonomial_weight_ne_zero (α : Ω) :
    P.basis.repr (P.primitiveMonomial (P.weight α)) α ≠ 0 :=
  P.repr_primitiveMonomial_ne_zero_iff.2 rfl

/-- The weight of a primitive basis element `ρ` is the multiset `{ρ}`. -/
@[simp]
theorem weight_primitives (ρ : P.primitives) : P.weight ρ = {ρ} :=
  P.repr_primitiveMonomial_ne_zero_iff.1 (by simp)

/-- The weight is additive: if `γ` occurs in `basis α * basis β`, then its weight is the sum of the
weights of `α` and `β`. -/
theorem weight_eq_add_of_repr_mul_ne_zero {α β γ : Ω}
    (h : P.basis.repr (P.basis α * P.basis β) γ ≠ 0) :
    P.weight γ = P.weight α + P.weight β := by
  rw [← repr_primitiveMonomial_ne_zero_iff, primitiveMonomial_add]
  exact P.basis.repr_mul_ne_zero P.mul_repr_nonneg (P.repr_primitiveMonomial_nonneg _)
    (P.repr_primitiveMonomial_nonneg _) (P.repr_primitiveMonomial_weight_ne_zero α)
    (P.repr_primitiveMonomial_weight_ne_zero β) h

/-- If the product of `β` and `γ` is a basis element `α`, then its weight is the sum of the weights
of `β` and `γ`. -/
theorem weight_eq_add_of_basis_eq_mul {α β γ : Ω} (h : P.basis α = P.basis β * P.basis γ) :
    P.weight α = P.weight β + P.weight γ :=
  P.weight_eq_add_of_repr_mul_ne_zero (by simp [← h])

/-- A basis element of weight `M + N` occurs in the product of a basis element of weight `M` and a
basis element of weight `N`. -/
theorem exists_repr_mul_ne_zero_of_weight_eq_add {α : Ω} {M N : Multiset P.primitives}
    (h : P.weight α = M + N) :
    ∃ β γ, P.weight β = M ∧ P.weight γ = N ∧ P.basis.repr (P.basis β * P.basis γ) α ≠ 0 := by
  rw [← repr_primitiveMonomial_ne_zero_iff, primitiveMonomial_add] at h
  obtain ⟨β, γ, hβ, hγ, hα⟩ := P.basis.exists_repr_ne_zero_of_repr_mul_ne_zero h
  exact ⟨β, γ, P.repr_primitiveMonomial_ne_zero_iff.1 hβ,
    P.repr_primitiveMonomial_ne_zero_iff.1 hγ, hα⟩

/-- The weight refines the degree: the degree of `α` is the sum of the degrees of the primitive
basis elements in its weight. -/
theorem sum_map_deg_weight (α : Ω) :
    ((P.weight α).map fun ρ : P.primitives => P.deg ρ).sum = P.deg α := by
  suffices h : ∀ (M : Multiset P.primitives) (α : Ω), P.weight α = M →
      (M.map fun ρ : P.primitives => P.deg ρ).sum = P.deg α from h _ α rfl
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro α hα
    rw [← repr_primitiveMonomial_ne_zero_iff, primitiveMonomial_zero, repr_one] at hα
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hα
    simp
  | cons ρ M ih =>
    intro α hα
    rw [← repr_primitiveMonomial_ne_zero_iff, primitiveMonomial_cons] at hα
    obtain ⟨β, γ, hβ, hγ, hα⟩ := P.basis.exists_repr_ne_zero_of_repr_mul_ne_zero hα
    rw [Module.Basis.repr_self] at hβ
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hβ
    rw [P.deg_eq_add_of_repr_mul_ne_zero hα, Multiset.map_cons, Multiset.sum_cons,
      ih γ (P.repr_primitiveMonomial_ne_zero_iff.1 hγ)]

/-- The degree of a primitive basis element occurring in the weight of `α` is at most the degree of
`α`. -/
theorem deg_le_deg_of_mem_weight {ρ : P.primitives} {α : Ω} (h : ρ ∈ P.weight α) :
    P.deg ρ ≤ P.deg α := by
  obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem h
  simp [← P.sum_map_deg_weight α, hM]

/-- The primitive basis elements in the weight of a basis element of degree `n` have degree at most
`n`. -/
theorem mem_primitivesLE_of_mem_weight {n : ℕ} {ρ : P.primitives} {α : Ω} (hα : α ∈ P.layer n)
    (h : ρ ∈ P.weight α) : ρ ∈ P.primitivesLE n :=
  P.mem_primitivesLE.2 ((P.deg_le_deg_of_mem_weight h).trans_eq (P.mem_layer.1 hα))

/-- Only the basis element `1` has weight `0`. -/
@[simp]
theorem weight_eq_zero_iff {α : Ω} : P.weight α = 0 ↔ α = P.one := by
  refine ⟨fun h => P.deg_eq_zero_iff.1 ?_, ?_⟩
  · rw [← sum_map_deg_weight, h, Multiset.map_zero, Multiset.sum_zero]
  · rintro rfl
    exact P.repr_primitiveMonomial_ne_zero_iff.1 (by simp)

@[simp]
theorem weight_one : P.weight P.one = 0 :=
  P.weight_eq_zero_iff.2 rfl

/-- A primitive basis element `ρ` occurs in the weight of `α` exactly when `ρ* α ≠ 0`. -/
theorem mem_weight_iff {ρ : P.primitives} {α : Ω} :
    ρ ∈ P.weight α ↔ P.adjoint (P.basis ρ) (P.basis α) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := Multiset.exists_cons_of_mem h
    rw [← Multiset.singleton_add] at hN
    obtain ⟨β, γ, hβ, -, hα⟩ := P.exists_repr_mul_ne_zero_of_weight_eq_add hN
    rw [← repr_primitiveMonomial_ne_zero_iff, primitiveMonomial_singleton,
      Module.Basis.repr_self] at hβ
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hβ
    exact P.adjoint_apply_basis_ne_zero_iff.2 ⟨γ, hα⟩
  · intro h
    obtain ⟨δ, hδ⟩ := P.adjoint_apply_basis_ne_zero_iff.1 h
    simp [P.weight_eq_add_of_repr_mul_ne_zero hδ]

end PSHAlgebra

end TauCeti
