/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import TauCeti.QuantumGroups.QuantumExteriorAlgebra.Basic

/-!
# The monomial basis of the quantum exterior algebra

The ordered monomials `x_S`, for `S` a finite subset of `ι`, form a basis of the quantum exterior
algebra `Λ_q(R^ι)` over every commutative ring `R` and for every `q : R`
(`TauCeti.QuantumExteriorAlgebra.basis`). In particular `Λ_q(R^ι)` is a free `R`-module, of
rank `2 ^ n` when `ι` has `n` elements and `R` is nontrivial.

## Implementation notes

The monomials span because their span contains `1` and the generators and is closed under
multiplication: a product of two monomials is `0` or a scalar multiple of a monomial
(`TauCeti.QuantumExteriorAlgebra.monomial_mul_monomial`). They are linearly independent because
the formula for left multiplication by a generator
(`TauCeti.QuantumExteriorAlgebra.x_mul_monomial_of_notMem`) defines a representation of
`Λ_q(R^ι)` on the free module `Finset ι →₀ R`, in which `x_S` sends the basis vector of `∅` to the
basis vector of `S`.

## Main definitions

* `TauCeti.QuantumExteriorAlgebra.basis q ι`: the basis of ordered monomials.

## Main statements

* `TauCeti.QuantumExteriorAlgebra.linearIndependent_monomial`: the monomials are linearly
  independent.
* `TauCeti.QuantumExteriorAlgebra.span_range_monomial`: the monomials span.
* `TauCeti.QuantumExteriorAlgebra.finrank_eq`: on `n` generators, over a nontrivial ring, the
  rank is `2 ^ n`.
-/

public section

noncomputable section

open scoped Finset

namespace TauCeti.QuantumExteriorAlgebra

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} [LinearOrder ι]

/-! ### Spanning -/

/-- The span of the ordered monomials is closed under multiplication. -/
private theorem mul_mem_span_range_monomial {a b : QuantumExteriorAlgebra q ι}
    (ha : a ∈ Submodule.span R (Set.range (monomial q)))
    (hb : b ∈ Submodule.span R (Set.range (monomial q))) :
    a * b ∈ Submodule.span R (Set.range (monomial q)) := by
  refine Submodule.mul_le.1 ?_ a ha b hb
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨S, rfl⟩, _, ⟨T, rfl⟩, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, monomial_mul_monomial]
  split_ifs
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S ∪ T, rfl⟩)
  · exact zero_mem _

/-- The ordered monomials span the quantum exterior algebra. -/
theorem span_range_monomial : Submodule.span R (Set.range (monomial q : Finset ι → _)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a ↦ ?_
  induction a using induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, ← monomial_empty q]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, rfl⟩)
  | x i => exact Submodule.subset_span ⟨{i}, monomial_singleton q i⟩
  | mul a b ha hb => exact mul_mem_span_range_monomial q ha hb
  | add a b ha hb => exact add_mem ha hb

/-! ### Linear independence -/

/-- Left multiplication by `xᵢ` on the free module `Finset ι →₀ R` on the finite subsets of `ι`:
the basis vector of `S` goes to `0` if `i ∈ S`, and to `(-q)^#{s ∈ S | s < i}` times the basis
vector of `S ∪ {i}` otherwise. -/
private def leftMulModel (i : ι) : Module.End R (Finset ι →₀ R) :=
  Finsupp.linearCombination R fun S ↦
    if i ∈ S then 0 else Finsupp.single (insert i S) ((-q) ^ #{j ∈ S | j < i})

private theorem leftMulModel_single (i : ι) (S : Finset ι) (r : R) :
    leftMulModel q i (Finsupp.single S r) =
      if i ∈ S then 0 else Finsupp.single (insert i S) (r * (-q) ^ #{j ∈ S | j < i}) := by
  rw [leftMulModel, Finsupp.linearCombination_single]
  split_ifs <;> simp

private theorem leftMulModel_mul_self (i : ι) : leftMulModel q i * leftMulModel q i = 0 := by
  ext S : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    leftMulModel_single, LinearMap.zero_apply]
  split_ifs <;> simp [leftMulModel_single]

private theorem leftMulModel_swap {i j : ι} (h : i < j) :
    leftMulModel q j * leftMulModel q i = -q • (leftMulModel q i * leftMulModel q j) := by
  ext S : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, leftMulModel_single]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S <;> simp [hi, hj, leftMulModel_single]
  by_cases hj : j ∈ S
  · simp [hi, hj, leftMulModel_single]
  have hij : i ≠ j := h.ne
  simp only [hi, hj, ite_false, leftMulModel_single, Finset.mem_insert, hij, hij.symm,
    or_false, Finset.insert_comm j i S, Finset.filter_insert, h, not_lt.2 h.le, ite_true,
    Finset.card_insert_of_notMem (by simp [hi] : i ∉ {k ∈ S | k < j}), Finsupp.smul_single,
    smul_eq_mul]
  congr 1
  ring

/-- The representation of the quantum exterior algebra on `Finset ι →₀ R` by the left
multiplication formulas. -/
private def model : QuantumExteriorAlgebra q ι →ₐ[R] Module.End R (Finset ι →₀ R) :=
  lift (leftMulModel q) (leftMulModel_mul_self q) fun _ _ h ↦ leftMulModel_swap q h

private theorem model_monomial (S : Finset ι) :
    model q (monomial q S) (Finsupp.single ∅ 1) = Finsupp.single S 1 := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    have hcount : #{j ∈ S | j < a} = 0 := by simpa using fun j hj ↦ (ha j hj).le
    rw [monomial_insert_of_forall_gt q ha, map_mul, mul_apply_eq_comp, ih, model, lift_x,
      leftMulModel_single]
    simp [haS, hcount]

/-- The ordered monomials of the quantum exterior algebra are linearly independent. -/
theorem linearIndependent_monomial : LinearIndependent R (monomial q : Finset ι → _) := by
  let f : QuantumExteriorAlgebra q ι →ₗ[R] Finset ι →₀ R :=
    LinearMap.applyₗ (Finsupp.single ∅ 1) ∘ₗ (model q).toLinearMap
  have hf : f ∘ monomial q = fun S ↦ Finsupp.single S 1 :=
    funext fun S ↦ by simpa [f] using model_monomial q S
  exact LinearIndependent.of_comp f (hf ▸ Finsupp.linearIndependent_single_one R (Finset ι))

/-! ### The basis -/

variable (ι)

/-- The **basis of ordered monomials** `x_S` of the quantum exterior algebra, indexed by the finite
subsets `S` of `ι`. -/
def basis : Module.Basis (Finset ι) R (QuantumExteriorAlgebra q ι) :=
  .mk (linearIndependent_monomial q) (span_range_monomial q).ge

/-- The basis vector indexed by `S` is the ordered monomial `x_S`. -/
@[simp]
theorem coe_basis : ⇑(basis q ι) = monomial q :=
  Module.Basis.coe_mk _ _

/-- The coordinates of the ordered monomial `x_S` in the monomial basis: `x_S` has coordinate `1`
at `S` and `0` elsewhere. -/
@[simp]
theorem basis_repr_monomial (S : Finset ι) :
    (basis q ι).repr (monomial q S) = Finsupp.single S 1 := by
  rw [← coe_basis q ι, Module.Basis.repr_self]

/-- The coordinates of the unit `1 = x_∅` in the monomial basis. -/
@[simp]
theorem basis_repr_one : (basis q ι).repr 1 = Finsupp.single ∅ 1 := by
  rw [← monomial_empty q, basis_repr_monomial]

/-- The coordinates of the generator `x_i`, the monomial of `{i}`, in the monomial basis. -/
@[simp]
theorem basis_repr_x (i : ι) : (basis q ι).repr (x q i) = Finsupp.single {i} 1 := by
  rw [← monomial_singleton q i, basis_repr_monomial]

/-- The quantum exterior algebra is a free module. -/
instance : Module.Free R (QuantumExteriorAlgebra q ι) :=
  .of_basis (basis q ι)

/-- On finitely many generators, the quantum exterior algebra is a finite module. -/
instance [Finite ι] : Module.Finite R (QuantumExteriorAlgebra q ι) :=
  have := Fintype.ofFinite ι
  .of_basis (basis q ι)

/-- On `n` generators, the quantum exterior algebra over a nontrivial ring is free of rank
`2 ^ n`. -/
@[simp]
theorem finrank_eq [Nontrivial R] [Fintype ι] :
    Module.finrank R (QuantumExteriorAlgebra q ι) = 2 ^ Fintype.card ι := by
  rw [Module.finrank_eq_card_basis (basis q ι), Fintype.card_finset]

end TauCeti.QuantumExteriorAlgebra
