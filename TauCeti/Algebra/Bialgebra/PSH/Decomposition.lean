/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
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
* `TauCeti.PSHAlgebra.primary`: the set `Ω(ρ)` of `ρ`-primary basis elements, with
  `TauCeti.PSHAlgebra.mem_primary_iff_exists_repr_pow_ne_zero` and
  `TauCeti.PSHAlgebra.deg_dvd_deg_of_mem_primary`.
* `TauCeti.PSHAlgebra.primaryEquiv`: **Zelevinsky's decomposition theorem** for the basis `Ω`, with
  `TauCeti.PSHAlgebra.weight_primaryEquiv` and `TauCeti.PSHAlgebra.weight_primaryEquiv_symm`
  describing the weights of a product and of its primary components.
* `TauCeti.PSHAlgebra.layerEquiv`: the decomposition theorem for the layer `Ω_n`.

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
def primary (ρ : P.primitives) : Set Ω :=
  {α | ∀ σ : P.primitives, σ ≠ ρ → P.adjoint (P.basis σ) (P.basis α) = 0}

theorem mem_primary {ρ : P.primitives} {α : Ω} :
    α ∈ P.primary ρ ↔ ∀ σ : P.primitives, σ ≠ ρ → P.adjoint (P.basis σ) (P.basis α) = 0 :=
  Iff.rfl

/-- The basis element `1` is `ρ`-primary for every `ρ`. -/
@[simp]
theorem one_mem_primary (ρ : P.primitives) : P.one ∈ P.primary ρ := fun σ _ => by
  rw [P.basis_one, adjoint_apply_one, (P.isPrimitiveElem_basis σ).counit_eq_zero, zero_smul]

/-- The only primitive basis element that is `ρ`-primary is `ρ`. -/
@[simp]
theorem primitives_mem_primary_iff {ρ σ : P.primitives} : (σ : Ω) ∈ P.primary ρ ↔ σ = ρ := by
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
  have expand : Coalgebra.comul (R := ℤ) (P.basis β') =
      ((P.basis.tensorProduct P.basis).repr (Coalgebra.comul (R := ℤ) (P.basis β'))).sum
        fun i c => c • (P.basis i.1 ⊗ₜ[ℤ] P.basis i.2) := by
    conv_lhs => rw [← (P.basis.tensorProduct P.basis).linearCombination_repr
      (Coalgebra.comul (R := ℤ) (P.basis β'))]
    simp [Finsupp.linearCombination_apply, Module.Basis.tensorProduct_apply']
  rw [inner_mul, Bialgebra.comul_mul, expand, Finsupp.sum, Finset.sum_mul, map_sum,
    Finset.sum_eq_single (β', P.one)]
  · rw [P.comul_repr, P.basis_one, mul_one, Module.Basis.repr_self, Finsupp.single_eq_same,
      one_smul, tensorInner_tmul_mul, adjoint_one, LinearMap.id_apply, ← inner_mul,
      P.adjoint_basis_basis_of_weight_eq hβ.symm, smul_one_mul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, P.inner_comm (P.basis β')]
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
theorem exists_basis_eq_mul_of_weight_eq_add {α : Ω} {M N : Multiset P.primitives}
    (hα : P.weight α = M + N) (h : Disjoint M N) :
    ∃ β γ, P.weight β = M ∧ P.weight γ = N ∧ P.basis α = P.basis β * P.basis γ := by
  obtain ⟨β, γ, rfl, rfl, hβγ⟩ := P.exists_repr_mul_ne_zero_of_weight_eq_add hα
  obtain ⟨α', hα'⟩ := P.exists_basis_eq_mul_of_disjoint h
  rw [← hα', Module.Basis.repr_self] at hβγ
  obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hβγ
  exact ⟨β, γ, rfl, rfl, hα'⟩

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
theorem mem_primary_iff {ρ : P.primitives} {α : Ω} :
    α ∈ P.primary ρ ↔ ∀ σ ∈ P.weight α, σ = ρ := by
  simp only [mem_primary, mem_weight_iff, ne_eq]
  exact forall_congr' fun σ => not_imp_comm

/-- The `ρ`-primary basis elements are those whose weight is a multiple of `ρ`. -/
theorem mem_primary_iff_exists_weight_eq_replicate {ρ : P.primitives} {α : Ω} :
    α ∈ P.primary ρ ↔ ∃ n, P.weight α = Multiset.replicate n ρ := by
  rw [mem_primary_iff, ← Multiset.eq_replicate_card]
  exact ⟨fun h => ⟨_, h⟩, by rintro ⟨n, h⟩; simp [h]⟩

/-- The `ρ`-primary basis elements are those occurring in a power of `ρ`. -/
theorem mem_primary_iff_exists_repr_pow_ne_zero {ρ : P.primitives} {α : Ω} :
    α ∈ P.primary ρ ↔ ∃ n : ℕ, P.basis.repr (P.basis ρ ^ n) α ≠ 0 := by
  simp only [mem_primary_iff_exists_weight_eq_replicate, ← repr_primitiveMonomial_ne_zero_iff,
    primitiveMonomial_replicate]

/-- If `γ` occurs in `basis α * basis β`, then `γ` is `ρ`-primary exactly when both `α` and `β` are.
So the span of the `ρ`-primary basis elements is closed under multiplication and
comultiplication. -/
theorem mem_primary_iff_of_repr_mul_ne_zero {ρ : P.primitives} {α β γ : Ω}
    (h : P.basis.repr (P.basis α * P.basis β) γ ≠ 0) :
    γ ∈ P.primary ρ ↔ α ∈ P.primary ρ ∧ β ∈ P.primary ρ := by
  simp only [mem_primary_iff, P.weight_eq_add_of_repr_mul_ne_zero h, Multiset.mem_add, or_imp,
    forall_and]

/-- The degree of a `ρ`-primary basis element is divisible by the degree of `ρ`. -/
theorem deg_dvd_deg_of_mem_primary {ρ : P.primitives} {α : Ω} (h : α ∈ P.primary ρ) :
    P.deg ρ ∣ P.deg α := by
  obtain ⟨n, hn⟩ := P.mem_primary_iff_exists_weight_eq_replicate.1 h
  simp [← P.sum_map_deg_weight α, hn]

/-! ### Products of primary basis elements -/

section Families

variable (a : ∀ ρ : P.primitives, P.primary ρ)

/-- A finite product of `ρ`-primary basis elements for distinct `ρ` is a basis element, and its
weight is the sum of the weights of the factors. -/
theorem exists_basis_eq_prod_primary (s : Finset P.primitives) :
    ∃ α, P.basis α = ∏ ρ ∈ s, P.basis (a ρ) ∧ P.weight α = ∑ ρ ∈ s, P.weight (a ρ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨P.one, by simp [P.basis_one]⟩
  | insert ρ s hρ ih =>
    obtain ⟨γ, hγ, hwγ⟩ := ih
    have hdisj : Disjoint (P.weight (a ρ)) (P.weight γ) := by
      refine Multiset.disjoint_left.2 fun {σ} hσ hσγ => hρ ?_
      rw [hwγ, Multiset.mem_sum] at hσγ
      obtain ⟨τ, hτ, hστ⟩ := hσγ
      rwa [← P.mem_primary_iff.1 (a ρ).property σ hσ, P.mem_primary_iff.1 (a τ).property σ hστ]
    obtain ⟨α, hα⟩ := P.exists_basis_eq_mul_of_disjoint hdisj
    refine ⟨α, ?_, ?_⟩
    · rw [Finset.prod_insert hρ, hα, hγ]
    · rw [Finset.sum_insert hρ, P.weight_eq_add_of_basis_eq_mul hα, hwγ]

variable {a} in
/-- The factors of a finite product of primary basis elements are determined by the product. -/
theorem eq_of_prod_basis_primary_eq {a' : ∀ ρ : P.primitives, P.primary ρ}
    {s : Finset P.primitives} (h : ∏ ρ ∈ s, P.basis (a ρ) = ∏ ρ ∈ s, P.basis (a' ρ)) :
    ∀ ρ ∈ s, a ρ = a' ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert ρ s hρ ih =>
    obtain ⟨γ, hγ, hwγ⟩ := P.exists_basis_eq_prod_primary a s
    obtain ⟨γ', hγ', hwγ'⟩ := P.exists_basis_eq_prod_primary a' s
    have notMem (b : ∀ ρ : P.primitives, P.primary ρ) : ρ ∉ ∑ τ ∈ s, P.weight (b τ) := by
      rw [Multiset.mem_sum]
      rintro ⟨τ, hτ, hρτ⟩
      exact hρ (P.mem_primary_iff.1 (b τ).property ρ hρτ ▸ hτ)
    obtain ⟨n, hn⟩ := P.mem_primary_iff_exists_weight_eq_replicate.1 (a ρ).property
    obtain ⟨n', hn'⟩ := P.mem_primary_iff_exists_weight_eq_replicate.1 (a' ρ).property
    obtain ⟨α, hα, hw⟩ := P.exists_basis_eq_prod_primary a (insert ρ s)
    obtain ⟨α', hα', hw'⟩ := P.exists_basis_eq_prod_primary a' (insert ρ s)
    obtain rfl : α = α' := P.basis.injective (by rw [hα, hα', h])
    rw [Finset.sum_insert hρ] at hw hw'
    -- The multiplicities of `ρ` in the weights of `a ρ` and `a' ρ` agree.
    have hnn' : n = n' := by
      have hcount := congr(Multiset.count ρ $(hw.symm.trans hw'))
      rwa [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero_of_notMem (notMem a),
        Multiset.count_eq_zero_of_notMem (notMem a'), hn, hn', Multiset.count_replicate_self,
        Multiset.count_replicate_self] at hcount
    rw [Finset.prod_insert hρ, Finset.prod_insert hρ, ← hγ, ← hγ',
      P.basis_mul_basis_inj_of_disjoint (by rw [hn, hn', hnn'])] at h
    · refine Finset.forall_mem_insert _ _ _ |>.2 ⟨Subtype.ext h.1, ih ?_⟩
      rw [← hγ, ← hγ', h.2]
    · rw [hn, hwγ]
      exact Multiset.disjoint_left.2 fun {σ} hσ => Multiset.eq_of_mem_replicate hσ ▸ notMem a

end Families

/-- Every basis element is a product of `ρ`-primary basis elements, where `ρ` runs over any finite
set `s` of primitive basis elements containing those in its weight. -/
theorem exists_basis_eq_prod_primary_of_weight_subset (s : Finset P.primitives) {α : Ω}
    (hα : ∀ ρ ∈ P.weight α, ρ ∈ s) :
    ∃ a : ∀ ρ : P.primitives, P.primary ρ,
      P.basis α = ∏ ρ ∈ s, P.basis (a ρ) ∧ ∀ ρ ∉ s, (a ρ : Ω) = P.one := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    obtain rfl := P.weight_eq_zero_iff.1 (Multiset.eq_zero_of_forall_notMem
      fun ρ hρ => Finset.notMem_empty ρ (hα ρ hρ))
    exact ⟨fun ρ => ⟨P.one, P.one_mem_primary ρ⟩, by simp [P.basis_one]⟩
  | insert ρ s hρ ih =>
    obtain ⟨β, γ, hβ, hγ, hαβγ⟩ := P.exists_basis_eq_mul_of_weight_eq_add
      (Multiset.filter_add_not (· = ρ) (P.weight α)).symm
      (Multiset.disjoint_left.2 fun {σ} hσ hσ' =>
        (Multiset.mem_filter.1 hσ').2 (Multiset.mem_filter.1 hσ).2)
    have hβρ : β ∈ P.primary ρ := P.mem_primary_iff.2 fun σ hσ => by
      rw [hβ] at hσ
      exact (Multiset.mem_filter.1 hσ).2
    obtain ⟨a, ha, ha1⟩ := ih (α := γ) fun σ hσ => by
      rw [hγ, Multiset.mem_filter] at hσ
      exact Finset.mem_of_mem_insert_of_ne (hα σ hσ.1) hσ.2
    refine ⟨Function.update a ρ ⟨β, hβρ⟩, ?_, fun σ hσ => ?_⟩
    · rw [Finset.prod_insert hρ, Function.update_self, hαβγ, ha]
      refine congrArg _ (Finset.prod_congr rfl fun σ hσ => ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hσ hρ)]
    · rw [Finset.mem_insert, not_or] at hσ
      rw [Function.update_of_ne hσ.1, ha1 σ hσ.2]

/-- The degree of a finite product of primary basis elements is the sum of their degrees. -/
theorem deg_eq_sum_of_basis_eq_prod_primary {a : ∀ ρ : P.primitives, P.primary ρ}
    {s : Finset P.primitives} {α : Ω} (h : P.basis α = ∏ ρ ∈ s, P.basis (a ρ)) :
    P.deg α = ∑ ρ ∈ s, P.deg (a ρ) := by
  obtain ⟨α', hα', hw⟩ := P.exists_basis_eq_prod_primary a s
  obtain rfl := P.basis.injective (h.trans hα'.symm)
  rw [← P.sum_map_deg_weight α, hw,
    Finset.sum_congr rfl fun ρ _ => (P.sum_map_deg_weight (a ρ)).symm]
  exact map_sum (Multiset.sumAddMonoidHom.comp
    (Multiset.mapAddMonoidHom fun ρ : P.primitives => P.deg ρ)) _ s

/-! ### The decomposition theorem -/

section Finprod

variable {a : ∀ ρ : P.primitives, P.primary ρ}

/-- A product of primary basis elements, almost all equal to `1`, is a finite product. -/
private theorem finprod_basis_primary_eq_prod {s : Finset P.primitives}
    (hs : {ρ | (a ρ : Ω) ≠ P.one} ⊆ s) :
    ∏ᶠ ρ, P.basis (a ρ) = ∏ ρ ∈ s, P.basis (a ρ) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun ρ hρ => hs fun h => hρ ?_
  simp [h, P.basis_one]

/-- A product of primary basis elements, almost all equal to `1`, is a basis element. -/
private theorem exists_basis_eq_finprod_primary (ha : {ρ | (a ρ : Ω) ≠ P.one}.Finite) :
    ∃ α, P.basis α = ∏ᶠ ρ, P.basis (a ρ) := by
  rw [P.finprod_basis_primary_eq_prod ha.coe_toFinset.ge]
  exact (P.exists_basis_eq_prod_primary a _).imp fun _ => And.left

end Finprod

/-- The basis element given by a finitely supported family of primary basis elements. -/
private noncomputable def primaryProd
    (a : {a : ∀ ρ : P.primitives, P.primary ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) : Ω :=
  (P.exists_basis_eq_finprod_primary a.property).choose

private theorem basis_primaryProd
    (a : {a : ∀ ρ : P.primitives, P.primary ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) :
    P.basis (P.primaryProd a) = ∏ᶠ ρ, P.basis (a.val ρ) :=
  (P.exists_basis_eq_finprod_primary a.property).choose_spec

private theorem bijective_primaryProd : Function.Bijective P.primaryProd := by
  classical
  constructor
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    replace h := congr(P.basis $h)
    set s := ha.toFinset ∪ ha'.toFinset with hs
    have has : {ρ | (a ρ : Ω) ≠ P.one} ⊆ s := by simp [hs]
    have has' : {ρ | (a' ρ : Ω) ≠ P.one} ⊆ s := by simp [hs]
    rw [basis_primaryProd, basis_primaryProd, P.finprod_basis_primary_eq_prod has,
      P.finprod_basis_primary_eq_prod has'] at h
    refine Subtype.ext (funext fun ρ => ?_)
    by_cases hρ : ρ ∈ s
    · exact P.eq_of_prod_basis_primary_eq h ρ hρ
    · exact Subtype.ext
        ((not_not.1 fun h => hρ (has h)).trans (not_not.1 fun h => hρ (has' h)).symm)
  · intro α
    obtain ⟨a, ha, ha1⟩ := P.exists_basis_eq_prod_primary_of_weight_subset (P.weight α).toFinset
      fun ρ => Multiset.mem_toFinset.2
    have has : {ρ | (a ρ : Ω) ≠ P.one} ⊆ (P.weight α).toFinset := fun ρ hρ =>
      not_not.1 fun h => hρ (ha1 ρ h)
    refine ⟨⟨a, (Finset.finite_toSet _).subset has⟩, P.basis.injective ?_⟩
    rw [basis_primaryProd, ha, P.finprod_basis_primary_eq_prod has]

/-- **Zelevinsky's decomposition theorem**, on the level of bases. Families `a` of `ρ`-primary basis
elements `a ρ`, one for each primitive basis element `ρ` and almost all equal to `1`, correspond
bijectively to basis elements. The bijection sends `a` to the product of the `a ρ`
(`basis_primaryEquiv`). -/
noncomputable def primaryEquiv :
    {a : ∀ ρ : P.primitives, P.primary ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite} ≃ Ω :=
  Equiv.ofBijective P.primaryProd P.bijective_primaryProd

/-- The bijection `primaryEquiv` is multiplication in `H`. -/
theorem basis_primaryEquiv
    (a : {a : ∀ ρ : P.primitives, P.primary ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) :
    P.basis (P.primaryEquiv a) = ∏ᶠ ρ, P.basis (a.val ρ) :=
  P.basis_primaryProd a

/-- Every basis element is the product of its primary components. -/
@[simp]
theorem finprod_basis_primaryEquiv_symm (α : Ω) :
    ∏ᶠ ρ, P.basis ((P.primaryEquiv.symm α).val ρ) = P.basis α := by
  rw [← basis_primaryEquiv, Equiv.apply_symm_apply]

/-- The degree of a product of primary basis elements is the sum of their degrees. -/
theorem deg_primaryEquiv
    (a : {a : ∀ ρ : P.primitives, P.primary ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) :
    P.deg (P.primaryEquiv a) = ∑ᶠ ρ, P.deg (a.val ρ) := by
  have hs : {ρ | (a.val ρ : Ω) ≠ P.one} ⊆ a.property.toFinset := a.property.coe_toFinset.ge
  rw [P.deg_eq_sum_of_basis_eq_prod_primary
    ((P.basis_primaryEquiv a).trans (P.finprod_basis_primary_eq_prod hs))]
  refine (finsum_eq_sum_of_support_subset _ fun ρ hρ => hs fun h => hρ ?_).symm
  simp [h]

/-- The weight of a product of primary basis elements is the sum of their weights. -/
theorem weight_primaryEquiv
    (a : {a : ∀ ρ : P.primitives, P.primary ρ // {ρ | (a ρ : Ω) ≠ P.one}.Finite}) :
    P.weight (P.primaryEquiv a) = ∑ᶠ ρ, P.weight (a.val ρ) := by
  have hs : {ρ | (a.val ρ : Ω) ≠ P.one} ⊆ a.property.toFinset := a.property.coe_toFinset.ge
  obtain ⟨α, hα, hw⟩ := P.exists_basis_eq_prod_primary a.val a.property.toFinset
  obtain rfl : P.primaryEquiv a = α := P.basis.injective <| by
    rw [hα, basis_primaryEquiv, P.finprod_basis_primary_eq_prod hs]
  rw [hw]
  refine (finsum_eq_sum_of_support_subset _ fun ρ hρ => hs fun h => hρ ?_).symm
  simp [h]

/-- The `ρ`-primary component of a basis element `α` has as its weight the part of the weight of `α`
at `ρ`. -/
theorem weight_primaryEquiv_symm [DecidableEq P.primitives] (α : Ω) (ρ : P.primitives) :
    P.weight ((P.primaryEquiv.symm α).val ρ) = Multiset.replicate ((P.weight α).count ρ) ρ := by
  obtain ⟨a, rfl⟩ := P.primaryEquiv.surjective α
  have ha : (Function.support fun σ => P.weight (a.val σ)).Finite :=
    a.property.subset fun σ hσ h => hσ (by simp [h])
  obtain ⟨n, hn⟩ := P.mem_primary_iff_exists_weight_eq_replicate.1 (a.val ρ).property
  rw [Equiv.symm_apply_apply, weight_primaryEquiv, ← Multiset.coe_countAddMonoidHom,
    AddMonoidHom.map_finsum _ ha, finsum_eq_single _ ρ fun σ hσ => ?_, hn]
  · simp
  · exact Multiset.count_eq_zero.2 fun h => hσ (P.mem_primary_iff.1 (a.val σ).property ρ h).symm

/-! ### The decomposition theorem in a fixed degree -/

section Layer

variable {s : Finset P.primitives}

private theorem prod_basis_updateFinset [DecidableEq P.primitives]
    (x : ∀ ρ : P.primitives, P.primary ρ) (a : ∀ ρ : s, P.primary ρ) :
    ∏ ρ ∈ s, P.basis (Function.updateFinset x s a ρ) = ∏ ρ : s, P.basis (a ρ) := by
  rw [← Finset.prod_coe_sort]
  simp only [Function.updateFinset_apply_of_mem (Subtype.property _)]

/-- A product of `ρ`-primary basis elements, with `ρ` running over a finite set `s` of primitive
basis elements, is a basis element whose degree is the sum of the degrees. -/
theorem exists_basis_eq_prod_coe_primary (a : ∀ ρ : s, P.primary ρ) :
    ∃ α, P.basis α = ∏ ρ : s, P.basis (a ρ) ∧ P.deg α = ∑ ρ : s, P.deg (a ρ) := by
  classical
  -- Extend `a` by `1` to all primitive basis elements.
  obtain ⟨α, hα, -⟩ := P.exists_basis_eq_prod_primary
    (Function.updateFinset (fun ρ => ⟨P.one, P.one_mem_primary ρ⟩) s a) s
  refine ⟨α, hα.trans (P.prod_basis_updateFinset _ a), ?_⟩
  rw [P.deg_eq_sum_of_basis_eq_prod_primary hα, ← Finset.sum_coe_sort]
  simp only [Function.updateFinset_apply_of_mem (Subtype.property _)]

/-- If the finite set `s` contains the primitive basis elements in the weight of `α`, then `α` is in
exactly one way a product of `ρ`-primary basis elements with `ρ` running over `s`. -/
theorem existsUnique_basis_eq_prod_coe_primary {α : Ω} (hα : ∀ ρ ∈ P.weight α, ρ ∈ s) :
    ∃! a : ∀ ρ : s, P.primary ρ, P.basis α = ∏ ρ : s, P.basis (a ρ) := by
  classical
  obtain ⟨a, ha, -⟩ := P.exists_basis_eq_prod_primary_of_weight_subset s hα
  refine ⟨fun ρ => a ρ, by rw [ha, ← Finset.prod_coe_sort], fun b hb => funext fun ρ => ?_⟩
  replace hb := ha.symm.trans (hb.trans (P.prod_basis_updateFinset a b).symm)
  rw [P.eq_of_prod_basis_primary_eq hb ρ ρ.property,
    Function.updateFinset_apply_of_mem ρ.property]

end Layer

/-- The basis element of degree `n` given by a family of primary basis elements of total degree
`n`. -/
private noncomputable def layerProd (n : ℕ)
    (a : {a : ∀ ρ : P.primitivesLE n, P.primary ρ // ∑ ρ, P.deg (a ρ) = n}) : P.layer n :=
  ⟨(P.exists_basis_eq_prod_coe_primary a.val).choose, P.mem_layer.2
    ((P.exists_basis_eq_prod_coe_primary a.val).choose_spec.2.trans a.property)⟩

private theorem basis_layerProd (n : ℕ)
    (a : {a : ∀ ρ : P.primitivesLE n, P.primary ρ // ∑ ρ, P.deg (a ρ) = n}) :
    P.basis (P.layerProd n a) = ∏ ρ, P.basis (a.val ρ) :=
  (P.exists_basis_eq_prod_coe_primary a.val).choose_spec.1

private theorem bijective_layerProd (n : ℕ) : Function.Bijective (P.layerProd n) := by
  refine (Function.bijective_iff_existsUnique _).2 fun ⟨α, hα⟩ => ?_
  have hα' : ∀ ρ ∈ P.weight α, ρ ∈ P.primitivesLE n := fun ρ hρ =>
    P.mem_primitivesLE.2 ((P.deg_le_deg_of_mem_weight hρ).trans_eq (P.mem_layer.1 hα))
  obtain ⟨a, ha, huniq⟩ := P.existsUnique_basis_eq_prod_coe_primary hα'
  obtain ⟨β, hβ, hdeg⟩ := P.exists_basis_eq_prod_coe_primary a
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
    {a : ∀ ρ : P.primitivesLE n, P.primary ρ // ∑ ρ, P.deg (a ρ) = n} ≃ P.layer n :=
  Equiv.ofBijective (P.layerProd n) (P.bijective_layerProd n)

/-- The bijection `layerEquiv` is multiplication in `H`. -/
theorem basis_layerEquiv (n : ℕ)
    (a : {a : ∀ ρ : P.primitivesLE n, P.primary ρ // ∑ ρ, P.deg (a ρ) = n}) :
    P.basis (P.layerEquiv n a) = ∏ ρ, P.basis (a.val ρ) :=
  P.basis_layerProd n a

-- `simp↓` applies the lemma before `simp` rewrites `Finset.univ` to `Finset.attach`, in the product
-- and in the type of `layerEquiv n`.
/-- Every basis element of degree `n` is the product of its primary components. -/
@[simp↓]
theorem prod_basis_layerEquiv_symm (n : ℕ) (α : P.layer n) :
    ∏ ρ, P.basis (((P.layerEquiv n).symm α).val ρ) = P.basis α := by
  rw [← basis_layerEquiv, Equiv.apply_symm_apply]

end PSHAlgebra

end TauCeti
