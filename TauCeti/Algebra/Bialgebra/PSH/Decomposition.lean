/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.PSH.Weight
import TauCeti.Data.Finset.Update

/-!
# Zelevinsky's decomposition theorem on the level of bases

Let `H` be a PSH-algebra with distinguished basis `Ω` and set `𝒞` of primitive basis elements. For
`ρ ∈ 𝒞` the *`ρ`-primary* basis elements are those killed by `σ*` for every `σ ∈ 𝒞` other than `ρ`;
equivalently, those occurring in a power of `ρ`. This file proves Zelevinsky's decomposition
theorem as a statement about the distinguished bases: a product of `ρ`-primary basis elements, one
for each `ρ ∈ 𝒞` and almost all equal to `1`, is again a basis element, and every basis element is
such a product in exactly one way. In degree `n` this describes the finite layer `Ω_n` by families
of primary basis elements indexed by the finitely many `ρ ∈ 𝒞` of degree at most `n`.

The main step concerns two factors. If the weights of `β` and `γ` are disjoint, then
`⟪β * γ, β' * γ'⟫ = ⟪β, β'⟫ * ⟪γ, γ'⟫` for every `β'` with the same weight as `β`. So `β * γ` has
nonnegative coordinates and norm one, which makes it a basis element.

## Main declarations

* `TauCeti.PSHAlgebra.inner_basis_mul_basis_of_disjoint`: orthogonality of products of basis
  elements with disjoint weights.
* `TauCeti.PSHAlgebra.exists_basis_eq_mul_of_disjoint`: the product of two basis elements with
  disjoint weights is a basis element.
* `TauCeti.PSHAlgebra.primaryBasis`: the set `Ω(ρ)` of `ρ`-primary basis elements, with
  `TauCeti.PSHAlgebra.mem_primaryBasis_iff_exists_repr_pow_ne_zero` and
  `TauCeti.PSHAlgebra.deg_dvd_deg_of_mem_primaryBasis`.
* `TauCeti.PSHAlgebra.primaryBasisEquiv`: **Zelevinsky's decomposition theorem** for the basis
  `Ω`, with `TauCeti.PSHAlgebra.weight_primaryBasisEquiv` and
  `TauCeti.PSHAlgebra.weight_primaryBasisEquiv_symm` describing the weights of a product and of its
  primary components.
* `TauCeti.PSHAlgebra.layerEquiv`: the decomposition theorem for the layer `Ω_n`, with
  `TauCeti.PSHAlgebra.layerEquiv_symm_apply` comparing its components with those of
  `primaryBasisEquiv`.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, Theorem 3.2.3 and
  Propositions 3.2.7 and 3.2.8.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace PSHAlgebra

variable {H Ω : Type*}

section Semiring

variable [Semiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-- The set `Ω(ρ)` of `ρ`-primary basis elements, for a primitive basis element `ρ`: those killed by
the adjoint multiplication operators of all other primitive basis elements. -/
def primaryBasis (ρ : P.primitives) : Set Ω :=
  {α | ∀ σ : P.primitives, σ ≠ ρ → P.adjoint (P.basis σ) (P.basis α) = 0}

theorem mem_primaryBasis {ρ : P.primitives} {α : Ω} :
    α ∈ P.primaryBasis ρ ↔ ∀ σ : P.primitives, σ ≠ ρ → P.adjoint (P.basis σ) (P.basis α) = 0 :=
  Iff.rfl

/-- The basis element `1` is `ρ`-primary for every `ρ`. -/
@[simp]
theorem one_mem_primaryBasis (ρ : P.primitives) : P.one ∈ P.primaryBasis ρ := fun σ _ => by
  rw [P.basis_one, adjoint_apply_one, (P.isPrimitiveElem_basis σ).counit_eq_zero, zero_smul]

/-- The only primitive basis element that is `ρ`-primary is `ρ`. -/
@[simp]
theorem primitives_mem_primaryBasis_iff {ρ σ : P.primitives} :
    (σ : Ω) ∈ P.primaryBasis ρ ↔ σ = ρ := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    have h1 := h σ hne
    rw [P.adjoint_basis_basis_self (P.isPrimitiveElem_basis σ), ← P.basis_one] at h1
    exact P.basis.ne_zero _ h1
  · rintro rfl τ hτ
    exact P.adjoint_basis_basis_of_ne (P.deg_primitives_pos τ) (P.isPrimitiveElem_basis σ)
      (Subtype.coe_ne_coe.2 hτ)

end Semiring

variable [CommSemiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-! ### Products of basis elements with disjoint weights -/

/-- For basis elements `β` and `β'` of the same weight, `β* β' = ⟪β, β'⟫ • 1`. So `β* β'` is `1` if
`β = β'` and `0` otherwise. -/
theorem adjoint_basis_basis_of_weight_eq {β β' : Ω} (h : P.weight β = P.weight β') :
    P.adjoint (P.basis β) (P.basis β') = P.inner (P.basis β) (P.basis β') • 1 := by
  refine P.basis.ext_elem fun γ => ?_
  rw [repr_adjoint_basis, map_smul, repr_one, Finsupp.smul_single, smul_eq_mul, mul_one,
    inner_basis_right]
  rcases eq_or_ne γ P.one with rfl | hγ
  · rw [P.basis_one, mul_one, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hγ]
    by_contra hne
    have := P.weight_eq_add_of_repr_mul_ne_zero hne
    rw [h, left_eq_add, weight_eq_zero_iff] at this
    exact hγ this

/-- If the weights of `β` and `γ` are disjoint and `β'` has the same weight as `β`, then
`⟪β * γ, β' * γ'⟫ = ⟪β, β'⟫ * ⟪γ, γ'⟫`. -/
theorem inner_basis_mul_basis_of_disjoint {β β' γ : Ω} (hβ : P.weight β = P.weight β')
    (h : Disjoint (P.weight β) (P.weight γ)) (γ' : Ω) :
    P.inner (P.basis β * P.basis γ) (P.basis β' * P.basis γ') =
      P.inner (P.basis β) (P.basis β') * P.inner (P.basis γ) (P.basis γ') := by
  classical
  -- Expand `Δ β'` in the basis `μ ⊗ ν`. Only the term `β' ⊗ 1` contributes, since `ν` occurring in
  -- `Δ β'` with `ν* γ ≠ 0` has weight contained in both `weight β` and `weight γ`.
  have hexpand : Coalgebra.comul (R := ℤ) (P.basis β') =
      ((P.basis.tensorProduct P.basis).repr (Coalgebra.comul (R := ℤ) (P.basis β'))).sum
        fun i c => c • (P.basis i.1 ⊗ₜ[ℤ] P.basis i.2) := by
    conv_lhs => rw [← (P.basis.tensorProduct P.basis).linearCombination_repr
      (Coalgebra.comul (R := ℤ) (P.basis β'))]
    simp [Finsupp.linearCombination_apply, Module.Basis.tensorProduct_apply']
  rw [inner_mul, Bialgebra.comul_mul, hexpand, Finsupp.sum, Finset.sum_mul, map_sum,
    Finset.sum_eq_single (β', P.one)]
  · -- The coefficient of `β' ⊗ 1` in `Δ β'` is `1`, and `β'* β = ⟪β, β'⟫ • 1`.
    have hcoeff : (P.basis.tensorProduct P.basis).repr (Coalgebra.comul (R := ℤ) (P.basis β'))
        (β', P.one) = 1 := by
      simp [P.comul_repr, P.basis_one]
    have hadj := P.adjoint_basis_basis_of_weight_eq hβ.symm
    rw [P.inner_comm] at hadj
    rw [hcoeff, one_smul, P.basis_one, tensorInner_tmul_mul, hadj, ← inner_mul]
    simp
  · rintro ⟨μ, ν⟩ hμν hne
    rw [Finsupp.mem_support_iff, P.comul_repr] at hμν
    rw [smul_mul_assoc, map_smul, tensorInner_tmul_mul]
    have hw := P.weight_eq_add_of_repr_mul_ne_zero hμν
    suffices hν : P.adjoint (P.basis ν) (P.basis γ) = 0 by simp [hν]
    by_contra hν
    obtain ⟨δ, hδ⟩ := P.adjoint_apply_basis_ne_zero_iff.1 hν
    have hw' := P.weight_eq_add_of_repr_mul_ne_zero hδ
    have hν0 : P.weight ν = 0 := Multiset.eq_zero_of_forall_notMem fun σ hσ =>
      Multiset.disjoint_left.1 h (by rw [hβ, hw]; exact Multiset.mem_add.2 (.inr hσ))
        (by rw [hw']; exact Multiset.mem_add.2 (.inl hσ))
    obtain rfl := P.weight_eq_zero_iff.1 hν0
    rw [P.basis_one, mul_one, Module.Basis.repr_self] at hμν
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hμν
    exact hne rfl
  · intro hβ'
    rw [Finsupp.notMem_support_iff.1 hβ', zero_smul, zero_mul, map_zero]

/-- The product of two basis elements with disjoint weights is a basis element. -/
theorem exists_basis_eq_mul_of_disjoint {β γ : Ω} (h : Disjoint (P.weight β) (P.weight γ)) :
    ∃ α, P.basis α = P.basis β * P.basis γ := by
  obtain ⟨α, hα⟩ := P.exists_eq_basis_of_inner_self_eq_one (P.mul_repr_nonneg β γ)
    (by simp [P.inner_basis_mul_basis_of_disjoint rfl h])
  exact ⟨α, hα.symm⟩

/-- A basis element whose weight is the sum of two disjoint multisets `M` and `N` is the product of
a basis element of weight `M` and a basis element of weight `N`. -/
theorem exists_basis_mul_basis_eq_of_weight_eq_add {α : Ω} {M N : Multiset P.primitives}
    (hα : P.weight α = M + N) (h : Disjoint M N) :
    ∃ β γ, P.weight β = M ∧ P.weight γ = N ∧ P.basis β * P.basis γ = P.basis α := by
  obtain ⟨β, γ, rfl, rfl, hβγ⟩ := P.exists_repr_mul_ne_zero_of_weight_eq_add hα
  obtain ⟨α', hα'⟩ := P.exists_basis_eq_mul_of_disjoint h
  rw [← hα', Module.Basis.repr_self] at hβγ
  obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hβγ
  exact ⟨β, γ, rfl, rfl, hα'.symm⟩

/-- The factors of a product of basis elements with prescribed disjoint weights are determined by
the product. -/
theorem basis_mul_basis_inj_of_disjoint {β β' γ γ' : Ω} (hβ : P.weight β = P.weight β')
    (h : Disjoint (P.weight β) (P.weight γ)) :
    P.basis β * P.basis γ = P.basis β' * P.basis γ' ↔ β = β' ∧ γ = γ' := by
  refine ⟨fun heq => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := P.inner_basis_mul_basis_of_disjoint hβ h γ'
  rw [← heq, P.inner_basis_mul_basis_of_disjoint rfl h γ] at h1
  classical
  simp only [inner_basis_left, Module.Basis.repr_self, Finsupp.single_apply, ite_true, mul_one,
    mul_ite, mul_zero] at h1
  grind

/-! ### Primary basis elements -/

/-- A basis element is `ρ`-primary exactly when `ρ` is the only primitive basis element in its
weight. -/
theorem mem_primaryBasis_iff {ρ : P.primitives} {α : Ω} :
    α ∈ P.primaryBasis ρ ↔ ∀ σ ∈ P.weight α, σ = ρ := by
  simp only [mem_primaryBasis, mem_weight_iff, ne_eq]
  exact forall_congr' fun σ => not_imp_comm

/-- The `ρ`-primary basis elements are those whose weight is a multiple of `ρ`. -/
theorem mem_primaryBasis_iff_exists_weight_eq_replicate {ρ : P.primitives} {α : Ω} :
    α ∈ P.primaryBasis ρ ↔ ∃ n, P.weight α = Multiset.replicate n ρ := by
  rw [mem_primaryBasis_iff, ← Multiset.eq_replicate_card]
  exact ⟨fun h => ⟨_, h⟩, by rintro ⟨n, h⟩; simp [h]⟩

/-- The `ρ`-primary basis elements are those occurring in a power of `ρ`. -/
theorem mem_primaryBasis_iff_exists_repr_pow_ne_zero {ρ : P.primitives} {α : Ω} :
    α ∈ P.primaryBasis ρ ↔ ∃ n : ℕ, P.basis.repr (P.basis ρ ^ n) α ≠ 0 := by
  simp only [mem_primaryBasis_iff_exists_weight_eq_replicate, ← repr_primitiveMonomial_ne_zero_iff,
    primitiveMonomial_replicate]

/-- If `γ` occurs in `basis α * basis β`, then `γ` is `ρ`-primary exactly when both `α` and `β` are.
So the span of the `ρ`-primary basis elements is closed under multiplication and
comultiplication. -/
theorem mem_primaryBasis_iff_of_repr_mul_ne_zero {ρ : P.primitives} {α β γ : Ω}
    (h : P.basis.repr (P.basis α * P.basis β) γ ≠ 0) :
    γ ∈ P.primaryBasis ρ ↔ α ∈ P.primaryBasis ρ ∧ β ∈ P.primaryBasis ρ := by
  simp only [mem_primaryBasis_iff, P.weight_eq_add_of_repr_mul_ne_zero h, Multiset.mem_add, or_imp,
    forall_and]

/-- The degree of a `ρ`-primary basis element is divisible by the degree of `ρ`. -/
theorem deg_dvd_deg_of_mem_primaryBasis {ρ : P.primitives} {α : Ω} (h : α ∈ P.primaryBasis ρ) :
    P.deg ρ ∣ P.deg α := by
  obtain ⟨n, hn⟩ := P.mem_primaryBasis_iff_exists_weight_eq_replicate.1 h
  simp [← P.sum_map_deg_weight α, hn]

/-! ### Products of primary basis elements -/

section Families

variable (a : ∀ ρ : P.primitives, P.primaryBasis ρ)

/-- The weight of the factor at `ρ` is disjoint from the weights of the factors at other primitive
basis elements. -/
private theorem disjoint_weight_sum_weight {s : Finset P.primitives} {ρ : P.primitives}
    (hρ : ρ ∉ s) : Disjoint (P.weight (a ρ)) (∑ τ ∈ s, P.weight (a τ)) := by
  refine Multiset.disjoint_finsetSum_right.2 fun τ hτ =>
    Multiset.disjoint_left.2 fun {σ} hσ hστ => hρ ?_
  rwa [← P.mem_primaryBasis_iff.1 (a ρ).property σ hσ,
    P.mem_primaryBasis_iff.1 (a τ).property σ hστ]

/-- A finite product of `ρ`-primary basis elements for distinct `ρ` is a basis element, and its
weight is the sum of the weights of the factors. -/
theorem exists_basis_eq_prod_primaryBasis (s : Finset P.primitives) :
    ∃ α, P.basis α = ∏ ρ ∈ s, P.basis (a ρ) ∧ P.weight α = ∑ ρ ∈ s, P.weight (a ρ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨P.one, by simp [P.basis_one]⟩
  | insert ρ s hρ ih =>
    obtain ⟨γ, hγ, hwγ⟩ := ih
    have hdisj : Disjoint (P.weight (a ρ)) (P.weight γ) := by
      rw [hwγ]
      exact P.disjoint_weight_sum_weight a hρ
    obtain ⟨α, hα⟩ := P.exists_basis_eq_mul_of_disjoint hdisj
    refine ⟨α, ?_, ?_⟩
    · rw [Finset.prod_insert hρ, hα, hγ]
    · rw [Finset.sum_insert hρ, P.weight_eq_add_of_basis_eq_mul hα, hwγ]

variable {a}

/-- The weight of a finite product of primary basis elements is the sum of their weights. -/
theorem weight_eq_sum_of_basis_eq_prod_primaryBasis {s : Finset P.primitives} {α : Ω}
    (h : P.basis α = ∏ ρ ∈ s, P.basis (a ρ)) : P.weight α = ∑ ρ ∈ s, P.weight (a ρ) := by
  obtain ⟨α', hα', hw⟩ := P.exists_basis_eq_prod_primaryBasis a s
  obtain rfl := P.basis.injective (h.trans hα'.symm)
  exact hw

/-- The degree of a finite product of primary basis elements is the sum of their degrees. -/
theorem deg_eq_sum_of_basis_eq_prod_primaryBasis {s : Finset P.primitives} {α : Ω}
    (h : P.basis α = ∏ ρ ∈ s, P.basis (a ρ)) : P.deg α = ∑ ρ ∈ s, P.deg (a ρ) := by
  rw [← P.sum_map_deg_weight α, P.weight_eq_sum_of_basis_eq_prod_primaryBasis h,
    ← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
  simp only [Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom, sum_map_deg_weight]

/-- In a finite product `α` of primary basis elements, the weight of the factor at `ρ` is the part
of the weight of `α` at `ρ`. -/
theorem weight_eq_replicate_of_basis_eq_prod_primaryBasis [DecidableEq P.primitives]
    {s : Finset P.primitives} {α : Ω} (h : P.basis α = ∏ ρ ∈ s, P.basis (a ρ)) {ρ : P.primitives}
    (hρ : ρ ∈ s) : P.weight (a ρ) = Multiset.replicate ((P.weight α).count ρ) ρ := by
  obtain ⟨n, hn⟩ := P.mem_primaryBasis_iff_exists_weight_eq_replicate.1 (a ρ).property
  rw [P.weight_eq_sum_of_basis_eq_prod_primaryBasis h, Multiset.count_sum',
    Finset.sum_eq_single_of_mem ρ hρ fun σ _ hσ => ?_, hn, Multiset.count_replicate_self]
  exact Multiset.count_eq_zero.2 fun hρσ =>
    hσ (P.mem_primaryBasis_iff.1 (a σ).property ρ hρσ).symm

/-- The factors of a finite product of primary basis elements are determined by the product. -/
theorem eq_of_prod_basis_primaryBasis_eq {a' : ∀ ρ : P.primitives, P.primaryBasis ρ}
    {s : Finset P.primitives} (h : ∏ ρ ∈ s, P.basis (a ρ) = ∏ ρ ∈ s, P.basis (a' ρ)) :
    ∀ ρ ∈ s, a ρ = a' ρ := by
  classical
  intro ρ hρ
  obtain ⟨α, hα, -⟩ := P.exists_basis_eq_prod_primaryBasis a s
  have hw : P.weight (a ρ) = P.weight (a' ρ) := by
    rw [P.weight_eq_replicate_of_basis_eq_prod_primaryBasis hα hρ,
      P.weight_eq_replicate_of_basis_eq_prod_primaryBasis (hα.trans h) hρ]
  -- Split off the factor at `ρ`. The weight of the remaining product is disjoint from its weight.
  obtain ⟨γ, hγ, hwγ⟩ := P.exists_basis_eq_prod_primaryBasis a (s.erase ρ)
  obtain ⟨γ', hγ', -⟩ := P.exists_basis_eq_prod_primaryBasis a' (s.erase ρ)
  have hdisj : Disjoint (P.weight (a ρ)) (P.weight γ) := by
    rw [hwγ]
    exact P.disjoint_weight_sum_weight a (Finset.notMem_erase ρ s)
  rw [← Finset.mul_prod_erase s (fun σ => P.basis (a σ)) hρ,
    ← Finset.mul_prod_erase s (fun σ => P.basis (a' σ)) hρ, ← hγ, ← hγ',
    P.basis_mul_basis_inj_of_disjoint hw hdisj] at h
  exact Subtype.ext h.1

end Families

/-- Every basis element is a product of `ρ`-primary basis elements, where `ρ` runs over any finite
set `s` of primitive basis elements containing those in its weight. -/
theorem exists_primaryBasis_family_basis_eq_prod_of_weight_subset (s : Finset P.primitives) {α : Ω}
    (hα : ∀ ρ ∈ P.weight α, ρ ∈ s) :
    ∃ a : ∀ ρ : P.primitives, P.primaryBasis ρ,
      P.basis α = ∏ ρ ∈ s, P.basis (a ρ) ∧ ∀ ρ ∉ s, (a ρ : Ω) = P.one := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    obtain rfl := P.weight_eq_zero_iff.1 (Multiset.eq_zero_of_forall_notMem
      fun ρ hρ => Finset.notMem_empty ρ (hα ρ hρ))
    exact ⟨fun ρ => ⟨P.one, P.one_mem_primaryBasis ρ⟩, by simp [P.basis_one]⟩
  | insert ρ s hρ ih =>
    obtain ⟨β, γ, hβ, hγ, hαβγ⟩ := P.exists_basis_mul_basis_eq_of_weight_eq_add
      (Multiset.filter_add_not (· = ρ) (P.weight α)).symm
      (Multiset.disjoint_left.2 fun {σ} hσ hσ' =>
        (Multiset.mem_filter.1 hσ').2 (Multiset.mem_filter.1 hσ).2)
    have hβρ : β ∈ P.primaryBasis ρ := P.mem_primaryBasis_iff.2 fun σ hσ => by
      rw [hβ] at hσ
      exact (Multiset.mem_filter.1 hσ).2
    obtain ⟨a, ha, ha1⟩ := ih (α := γ) fun σ hσ => by
      rw [hγ, Multiset.mem_filter] at hσ
      exact Finset.mem_of_mem_insert_of_ne (hα σ hσ.1) hσ.2
    refine ⟨Function.update a ρ ⟨β, hβρ⟩, ?_, fun σ hσ => ?_⟩
    · rw [Finset.prod_insert hρ, Function.update_self, ← hαβγ, ha]
      refine congrArg _ (Finset.prod_congr rfl fun σ hσ => ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hσ hρ)]
    · rw [Finset.mem_insert, not_or] at hσ
      rw [Function.update_of_ne hσ.1, ha1 σ hσ.2]

/-! ### The decomposition theorem -/

section Finprod

variable {a : ∀ ρ : P.primitives, P.primaryBasis ρ}

/-- For a function `f` on basis elements with `f 1 = 1`, the product of the values of `f` on a
family of primary basis elements, almost all equal to `1`, is a finite product. -/
@[to_additive /-- For a function `f` on basis elements with `f 1 = 0`, the sum of the values of `f`
on a family of primary basis elements, almost all equal to `1`, is a finite sum. -/]
private theorem finprod_primaryBasis_eq_prod {M : Type*} [CommMonoid M] {f : Ω → M}
    (hf : f P.one = 1) {s : Finset P.primitives} (hs : {ρ | (a ρ : Ω) ≠ P.one} ⊆ s) :
    ∏ᶠ ρ, f (a ρ) = ∏ ρ ∈ s, f (a ρ) :=
  finprod_eq_prod_of_mulSupport_subset _ fun ρ hρ => hs fun h => hρ (by simp [h, hf])

/-- A product of primary basis elements, almost all equal to `1`, is a basis element. -/
private theorem exists_basis_eq_finprod_primaryBasis (ha : {ρ | (a ρ : Ω) ≠ P.one}.Finite) :
    ∃ α, P.basis α = ∏ᶠ ρ, P.basis (a ρ) := by
  rw [P.finprod_primaryBasis_eq_prod P.basis_one ha.coe_toFinset.ge]
  exact (P.exists_basis_eq_prod_primaryBasis a _).imp fun _ => And.left

end Finprod

/-- The basis element given by a finitely supported family of primary basis elements. -/
private noncomputable def primaryProd
    (a : {a : ∀ ρ : P.primitives, P.primaryBasis ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) : Ω :=
  (P.exists_basis_eq_finprod_primaryBasis a.property).choose

private theorem basis_primaryProd
    (a : {a : ∀ ρ : P.primitives, P.primaryBasis ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) :
    P.basis (P.primaryProd a) = ∏ᶠ ρ, P.basis (a.val ρ) :=
  (P.exists_basis_eq_finprod_primaryBasis a.property).choose_spec

private theorem bijective_primaryProd : Function.Bijective P.primaryProd := by
  classical
  constructor
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    replace h := congr(P.basis $h)
    set s := ha.toFinset ∪ ha'.toFinset with hs
    have has : {ρ | (a ρ : Ω) ≠ P.one} ⊆ s := by simp [hs]
    have has' : {ρ | (a' ρ : Ω) ≠ P.one} ⊆ s := by simp [hs]
    rw [basis_primaryProd, basis_primaryProd, P.finprod_primaryBasis_eq_prod P.basis_one has,
      P.finprod_primaryBasis_eq_prod P.basis_one has'] at h
    refine Subtype.ext (funext fun ρ => ?_)
    by_cases hρ : ρ ∈ s
    · exact P.eq_of_prod_basis_primaryBasis_eq h ρ hρ
    · exact Subtype.ext
        ((not_not.1 fun h => hρ (has h)).trans (not_not.1 fun h => hρ (has' h)).symm)
  · intro α
    obtain ⟨a, ha, ha1⟩ := P.exists_primaryBasis_family_basis_eq_prod_of_weight_subset
      (P.weight α).toFinset fun ρ => Multiset.mem_toFinset.2
    have has : {ρ | (a ρ : Ω) ≠ P.one} ⊆ (P.weight α).toFinset := fun ρ hρ =>
      not_not.1 fun h => hρ (ha1 ρ h)
    refine ⟨⟨a, (Finset.finite_toSet _).subset has⟩, P.basis.injective ?_⟩
    rw [basis_primaryProd, ha, P.finprod_primaryBasis_eq_prod P.basis_one has]

/-- **Zelevinsky's decomposition theorem**, on the level of bases. Families `a` of `ρ`-primary basis
elements `a ρ`, one for each primitive basis element `ρ` and almost all equal to `1`, correspond
bijectively to basis elements. The bijection sends `a` to the product of the `a ρ`
(`basis_primaryBasisEquiv`). -/
noncomputable def primaryBasisEquiv :
    {a : ∀ ρ : P.primitives, P.primaryBasis ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite} ≃ Ω :=
  Equiv.ofBijective P.primaryProd P.bijective_primaryProd

/-- The bijection `primaryBasisEquiv` is multiplication in `H`. -/
@[simp]
theorem basis_primaryBasisEquiv
    (a : {a : ∀ ρ : P.primitives, P.primaryBasis ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) :
    P.basis (P.primaryBasisEquiv a) = ∏ᶠ ρ, P.basis (a.val ρ) :=
  P.basis_primaryProd a

/-- Every basis element is the product of its primary components. -/
@[simp]
theorem finprod_basis_primaryBasisEquiv_symm (α : Ω) :
    ∏ᶠ ρ, P.basis ((P.primaryBasisEquiv.symm α).val ρ) = P.basis α := by
  rw [← basis_primaryBasisEquiv, Equiv.apply_symm_apply]

private theorem basis_primaryBasisEquiv_eq_prod
    (a : {a : ∀ ρ : P.primitives, P.primaryBasis ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite})
    {s : Finset P.primitives} (hs : {ρ | (a.val ρ : Ω) ≠ P.one} ⊆ s) :
    P.basis (P.primaryBasisEquiv a) = ∏ ρ ∈ s, P.basis (a.val ρ) :=
  (P.basis_primaryBasisEquiv a).trans (P.finprod_primaryBasis_eq_prod P.basis_one hs)

/-- The degree of a product of primary basis elements is the sum of their degrees. -/
@[simp]
theorem deg_primaryBasisEquiv
    (a : {a : ∀ ρ : P.primitives, P.primaryBasis ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) :
    P.deg (P.primaryBasisEquiv a) = ∑ᶠ ρ, P.deg (a.val ρ) := by
  have hs : {ρ | (a.val ρ : Ω) ≠ P.one} ⊆ a.property.toFinset := a.property.coe_toFinset.ge
  rw [P.finsum_primaryBasis_eq_sum P.deg_one hs]
  exact P.deg_eq_sum_of_basis_eq_prod_primaryBasis (P.basis_primaryBasisEquiv_eq_prod a hs)

/-- The weight of a product of primary basis elements is the sum of their weights. -/
@[simp]
theorem weight_primaryBasisEquiv
    (a : {a : ∀ ρ : P.primitives, P.primaryBasis ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) :
    P.weight (P.primaryBasisEquiv a) = ∑ᶠ ρ, P.weight (a.val ρ) := by
  have hs : {ρ | (a.val ρ : Ω) ≠ P.one} ⊆ a.property.toFinset := a.property.coe_toFinset.ge
  rw [P.finsum_primaryBasis_eq_sum P.weight_one hs]
  exact P.weight_eq_sum_of_basis_eq_prod_primaryBasis (P.basis_primaryBasisEquiv_eq_prod a hs)

/-- The `ρ`-primary component of a basis element `α` has as its weight the part of the weight of `α`
at `ρ`. -/
theorem weight_primaryBasisEquiv_symm [DecidableEq P.primitives] (α : Ω) (ρ : P.primitives) :
    P.weight ((P.primaryBasisEquiv.symm α).val ρ) =
      Multiset.replicate ((P.weight α).count ρ) ρ := by
  obtain ⟨a, rfl⟩ := P.primaryBasisEquiv.surjective α
  rw [Equiv.symm_apply_apply]
  have hs : {σ | (a.val σ : Ω) ≠ P.one} ⊆ ↑(insert ρ a.property.toFinset) := by
    rw [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Set.subset_insert _ _
  exact P.weight_eq_replicate_of_basis_eq_prod_primaryBasis
    (P.basis_primaryBasisEquiv_eq_prod a hs) (Finset.mem_insert_self ρ _)

/-- The `ρ`-primary component of a basis element `α` is `1` exactly when `ρ` does not occur in the
weight of `α`. -/
@[simp]
theorem primaryBasisEquiv_symm_eq_one_iff {α : Ω} {ρ : P.primitives} :
    ((P.primaryBasisEquiv.symm α).val ρ : Ω) = P.one ↔ ρ ∉ P.weight α := by
  classical
  rw [← weight_eq_zero_iff, weight_primaryBasisEquiv_symm, ← Multiset.card_eq_zero,
    Multiset.card_replicate, Multiset.count_eq_zero]

/-- The `ρ`-primary component of a basis element of degree less than the degree of `ρ` is `1`. -/
theorem primaryBasisEquiv_symm_eq_one_of_deg_lt {α : Ω} {ρ : P.primitives}
    (h : P.deg α < P.deg ρ) : ((P.primaryBasisEquiv.symm α).val ρ : Ω) = P.one :=
  P.primaryBasisEquiv_symm_eq_one_iff.2 fun hρ => (P.deg_le_deg_of_mem_weight hρ).not_gt h

/-! ### The decomposition theorem in a fixed degree -/

section Layer

variable {s : Finset P.primitives}

private theorem prod_basis_updateFinset [DecidableEq P.primitives]
    (x : ∀ ρ : P.primitives, P.primaryBasis ρ) (a : ∀ ρ : s, P.primaryBasis ρ) :
    ∏ ρ ∈ s, P.basis (Function.updateFinset x s a ρ) = ∏ ρ : s, P.basis (a ρ) := by
  rw [← Finset.prod_coe_sort]
  simp only [Function.updateFinset_apply_of_mem (Subtype.property _)]

/-- A product of `ρ`-primary basis elements, with `ρ` running over a finite set `s` of primitive
basis elements, is a basis element whose degree is the sum of the degrees. -/
theorem exists_basis_eq_prod_coe_primaryBasis (a : ∀ ρ : s, P.primaryBasis ρ) :
    ∃ α, P.basis α = ∏ ρ : s, P.basis (a ρ) ∧ P.deg α = ∑ ρ : s, P.deg (a ρ) := by
  classical
  -- Extend `a` by `1` to all primitive basis elements.
  obtain ⟨α, hα, -⟩ := P.exists_basis_eq_prod_primaryBasis
    (Function.updateFinset (fun ρ => ⟨P.one, P.one_mem_primaryBasis ρ⟩) s a) s
  refine ⟨α, hα.trans (P.prod_basis_updateFinset _ a), ?_⟩
  rw [P.deg_eq_sum_of_basis_eq_prod_primaryBasis hα, ← Finset.sum_coe_sort]
  simp only [Function.updateFinset_apply_of_mem (Subtype.property _)]

/-- If the finite set `s` contains the primitive basis elements in the weight of `α`, then `α` is in
exactly one way a product of `ρ`-primary basis elements with `ρ` running over `s`. -/
theorem existsUnique_primaryBasis_family_basis_eq_prod_coe_of_weight_subset {α : Ω}
    (hα : ∀ ρ ∈ P.weight α, ρ ∈ s) :
    ∃! a : ∀ ρ : s, P.primaryBasis ρ, P.basis α = ∏ ρ : s, P.basis (a ρ) := by
  classical
  obtain ⟨a, ha, -⟩ := P.exists_primaryBasis_family_basis_eq_prod_of_weight_subset s hα
  refine ⟨fun ρ => a ρ, by rw [ha, ← Finset.prod_coe_sort], fun b hb => funext fun ρ => ?_⟩
  replace hb := ha.symm.trans (hb.trans (P.prod_basis_updateFinset a b).symm)
  rw [P.eq_of_prod_basis_primaryBasis_eq hb ρ ρ.property,
    Function.updateFinset_apply_of_mem ρ.property]

end Layer

/-- The basis element of degree `n` given by a family of primary basis elements of total degree
`n`. -/
private noncomputable def layerProd (n : ℕ)
    (a : {a : ∀ ρ : P.primitivesLE n, P.primaryBasis ρ // ∑ ρ, P.deg (a ρ) = n}) : P.layer n :=
  ⟨(P.exists_basis_eq_prod_coe_primaryBasis a.val).choose, P.mem_layer.2
    ((P.exists_basis_eq_prod_coe_primaryBasis a.val).choose_spec.2.trans a.property)⟩

private theorem basis_layerProd (n : ℕ)
    (a : {a : ∀ ρ : P.primitivesLE n, P.primaryBasis ρ // ∑ ρ, P.deg (a ρ) = n}) :
    P.basis (P.layerProd n a) = ∏ ρ, P.basis (a.val ρ) :=
  (P.exists_basis_eq_prod_coe_primaryBasis a.val).choose_spec.1

private theorem bijective_layerProd (n : ℕ) : Function.Bijective (P.layerProd n) := by
  refine (Function.bijective_iff_existsUnique _).2 fun ⟨α, hα⟩ => ?_
  obtain ⟨a, ha, huniq⟩ := P.existsUnique_primaryBasis_family_basis_eq_prod_coe_of_weight_subset
    fun _ => P.mem_primitivesLE_of_mem_weight hα
  obtain ⟨β, hβ, hdeg⟩ := P.exists_basis_eq_prod_coe_primaryBasis a
  obtain rfl := P.basis.injective (ha.trans hβ.symm)
  refine ⟨⟨a, hdeg.symm.trans (P.mem_layer.1 hα)⟩, Subtype.ext (P.basis.injective ?_),
    fun b hb => Subtype.ext (huniq _ ?_)⟩
  · rw [basis_layerProd, ha]
  · simpa only [hb] using P.basis_layerProd n b

/-- **Zelevinsky's decomposition theorem** for the layer `Ω_n`. The basis elements of degree `n`
correspond bijectively to the families of `ρ`-primary basis elements, indexed by the primitive basis
elements `ρ` of degree at most `n`, whose degrees add up to `n`. The bijection is multiplication in
`H` (`basis_layerEquiv`). -/
noncomputable def layerEquiv (n : ℕ) :
    {a : ∀ ρ : P.primitivesLE n, P.primaryBasis ρ // ∑ ρ, P.deg (a ρ) = n} ≃ P.layer n :=
  Equiv.ofBijective (P.layerProd n) (P.bijective_layerProd n)

-- `simp↓` applies the next two lemmas before `simp` rewrites `Finset.univ` to `Finset.attach`, in
-- the products and in the type of `layerEquiv n`.
/-- The bijection `layerEquiv` is multiplication in `H`. -/
@[simp↓]
theorem basis_layerEquiv (n : ℕ)
    (a : {a : ∀ ρ : P.primitivesLE n, P.primaryBasis ρ // ∑ ρ, P.deg (a ρ) = n}) :
    P.basis (P.layerEquiv n a) = ∏ ρ, P.basis (a.val ρ) :=
  P.basis_layerProd n a

/-- Every basis element of degree `n` is the product of its primary components. -/
@[simp↓]
theorem prod_basis_layerEquiv_symm (n : ℕ) (α : P.layer n) :
    ∏ ρ, P.basis (((P.layerEquiv n).symm α).val ρ) = P.basis α := by
  rw [← basis_layerEquiv, Equiv.apply_symm_apply]

/-- The primary components of a basis element of degree `n` under `layerEquiv n` are its components
under `primaryBasisEquiv`. The components of the latter at the remaining `ρ`, those of degree
greater than `n`, are `1` by `primaryBasisEquiv_symm_eq_one_of_deg_lt`. -/
theorem layerEquiv_symm_apply (n : ℕ) (α : P.layer n) (ρ : P.primitivesLE n) :
    ((P.layerEquiv n).symm α).val ρ = (P.primaryBasisEquiv.symm α).val ρ := by
  have hα : ∀ σ ∈ P.weight α, σ ∈ P.primitivesLE n := fun _ =>
    P.mem_primitivesLE_of_mem_weight α.property
  have hs : {σ | ((P.primaryBasisEquiv.symm α).val σ : Ω) ≠ P.one} ⊆ P.primitivesLE n :=
    fun σ hσ => hα σ (not_not.1 fun h => hσ (P.primaryBasisEquiv_symm_eq_one_iff.2 h))
  have hprod : P.basis α =
      ∏ σ : P.primitivesLE n, P.basis ((P.primaryBasisEquiv.symm α).val σ) := by
    rw [Finset.prod_coe_sort (P.primitivesLE n) fun σ =>
        P.basis ((P.primaryBasisEquiv.symm α).val σ),
      ← P.finprod_primaryBasis_eq_prod P.basis_one hs, finprod_basis_primaryBasisEquiv_symm]
  exact congrFun ((P.existsUnique_primaryBasis_family_basis_eq_prod_coe_of_weight_subset hα).unique
    (P.prod_basis_layerEquiv_symm n α).symm hprod) ρ

end PSHAlgebra

end TauCeti
