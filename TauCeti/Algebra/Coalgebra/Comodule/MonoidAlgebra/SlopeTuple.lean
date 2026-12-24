/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character
public import TauCeti.Algebra.Order.BigOperators.Majorization

/-!
# The slope tuple of a representation of a diagonalizable group

Let `G` be a monoid, let `V` be a finite-dimensional comodule over `k[G]`, and let `ν : G →*
Multiplicative M` be a homomorphism to a linearly ordered additive monoid. A weight `g` of `V` has
the slope `⟨g, ν⟩ = ν g`, and the **slope tuple** of `V` lists the slopes of the weights, with
multiplicity, in decreasing order.

When `G` is a commutative group, `V` is a representation of the diagonalizable group `D(G)`. Then
`ν` is a cocharacter of `D(G)` for `M = ℤ`, and a rational cocharacter for `M = ℚ`.

Let `G` be a commutative group. For two homomorphisms `ν` and `ν'` to a linearly ordered additive
group the slope tuples are compared by the dominance order: equal totals, and an inequality between
the sums of the `r` largest slopes for every `r`. This holds as soon as each `g` satisfies `ν g ≤ ν'
(σ g)` for some automorphism `σ` of `G` that fixes the formal character of `V`. In the applications
`σ` is an element of a Weyl group.

## Main declarations

* `TauCeti.Comodule.slopeTuple`: the slopes of the weights in decreasing order.
* `Module.Basis.exists_equiv_comoduleSlopeTuple_eq`: the slope tuple is a rearrangement of the
  slopes of any basis of weight vectors, and `TauCeti.Comodule.antitone_slopeTuple`: it is
  decreasing.
* `Module.Basis.dominates_comoduleSlopeTuple_iff_majorizes`: dominance of slope tuples is
  majorization of the slopes of any basis of weight vectors.
* `TauCeti.Comodule.dominates_slopeTuple_of_forall_exists_mulEquiv`: the comparison of slope tuples
  through automorphisms of a commutative group `G` that fix the formal character.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of `F`-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181, Lemma 2.2.
-/

public section

open Module

namespace TauCeti.Comodule

universe u v w x

variable {k : Type u} {G : Type v} [Field k]
variable {V : Type w} [AddCommGroup V] [Module k V] [Comodule k (MonoidAlgebra k G) V]

section SlopeTuple

variable [FiniteDimensional k V]

section Monoid

variable [Monoid G] {M : Type x} [AddCommMonoid M] [LinearOrder M]

variable (k G V) in
/-- **The slope tuple** of a finite-dimensional comodule `V` over `k[G]` for a homomorphism
`ν : G →* Multiplicative M`: the slopes `ν g` of the weights `g` of `V`, with multiplicity, in
decreasing order. -/
noncomputable def slopeTuple (ν : G →* Multiplicative M) : Fin (finrank k V) → M :=
  let s := fun i ↦ (ν ((exists_basis_fin_mem_weightSpace k G V).choose_spec.choose i)).toAdd
  s ∘ Tuple.sortDesc s

variable (k G V) in
/-- The slope tuple is decreasing. -/
theorem antitone_slopeTuple (ν : G →* Multiplicative M) : Antitone (slopeTuple k G V ν) := by
  unfold slopeTuple
  exact Tuple.antitone_sortDesc _

/-- **The slope tuple is a rearrangement of the slopes of any basis of weight vectors.** -/
theorem _root_.Module.Basis.exists_equiv_comoduleSlopeTuple_eq {ι : Type*}
    (b : Basis ι k V) {wt : ι → G} (hb : ∀ i, b i ∈ weightSpace k G V (wt i))
    (ν : G →* Multiplicative M) :
    ∃ e : Fin (finrank k V) ≃ ι, ∀ i, slopeTuple k G V ν i = (ν (wt (e i))).toAdd := by
  let wt₀ := (exists_basis_fin_mem_weightSpace k G V).choose_spec.choose
  obtain ⟨e, he⟩ := Basis.exists_equiv_comoduleWeight_eq _
    (exists_basis_fin_mem_weightSpace k G V).choose_spec.choose_spec b hb 1 fun _ ↦ rfl
  refine ⟨(Tuple.sortDesc fun i ↦ (ν (wt₀ i)).toAdd).trans e, fun i ↦ ?_⟩
  rw [Equiv.trans_apply, he, Equiv.Perm.one_apply, slopeTuple, Function.comp_apply]

/-- The slope tuple is the tuple of slopes of any basis of weight vectors that is ordered by
decreasing slopes. -/
theorem _root_.Module.Basis.comoduleSlopeTuple_eq_of_antitone
    (b : Basis (Fin (finrank k V)) k V) {wt : Fin (finrank k V) → G}
    (hb : ∀ i, b i ∈ weightSpace k G V (wt i)) {ν : G →* Multiplicative M}
    (hν : Antitone fun i ↦ (ν (wt i)).toAdd) :
    slopeTuple k G V ν = fun i ↦ (ν (wt i)).toAdd := by
  obtain ⟨e, he⟩ := b.exists_equiv_comoduleSlopeTuple_eq hb ν
  have h : slopeTuple k G V ν = (fun i ↦ (ν (wt i)).toAdd) ∘ e := funext he
  rw [h]
  exact Tuple.unique_antitone (τ := 1) (h ▸ antitone_slopeTuple k G V ν) hν

/-- The sum of the slopes over any basis of weight vectors is the total of the slope tuple. -/
theorem _root_.Module.Basis.sum_comoduleSlopeTuple {ι : Type*} [Fintype ι]
    (b : Basis ι k V) {wt : ι → G} (hb : ∀ i, b i ∈ weightSpace k G V (wt i))
    (ν : G →* Multiplicative M) :
    ∑ i, slopeTuple k G V ν i = ∑ i, (ν (wt i)).toAdd := by
  obtain ⟨e, he⟩ := b.exists_equiv_comoduleSlopeTuple_eq hb ν
  exact Fintype.sum_equiv e _ _ he

/-- **Dominance of slope tuples is majorization of the slopes of a basis of weight vectors.** -/
theorem _root_.Module.Basis.dominates_comoduleSlopeTuple_iff_majorizes [IsOrderedAddMonoid M]
    {ι : Type*} [Fintype ι]
    (b : Basis ι k V) {wt : ι → G} (hb : ∀ i, b i ∈ weightSpace k G V (wt i))
    (ν ν' : G →* Multiplicative M) :
    Dominates (slopeTuple k G V ν) (slopeTuple k G V ν') ↔
      Majorizes (fun i ↦ (ν (wt i)).toAdd) fun i ↦ (ν' (wt i)).toAdd := by
  let wt₀ := (exists_basis_fin_mem_weightSpace k G V).choose_spec.choose
  obtain ⟨e, he⟩ := Basis.exists_equiv_comoduleWeight_eq _
    (exists_basis_fin_mem_weightSpace k G V).choose_spec.choose_spec b hb 1 fun _ ↦ rfl
  have h (μ : G →* Multiplicative M) :
      (fun i ↦ (μ (wt i)).toAdd) ∘ e = fun i ↦ (μ (wt₀ i)).toAdd :=
    funext fun i ↦ congrArg (fun g ↦ (μ g).toAdd) (he i)
  -- The slope tuples are the decreasing rearrangements of the slopes of the weights `wt₀`.
  rw [← majorizes_comp_equiv_iff e, h, h]
  exact (majorizes_iff_dominates (fun i ↦ (ν (wt₀ i)).toAdd) fun i ↦ (ν' (wt₀ i)).toAdd).symm

end Monoid

/-- **Comparison of slope tuples through symmetries of the formal character.** Let `ν` and `ν'` be
homomorphisms from a commutative group `G` to a linearly ordered additive group. Suppose that for
each `g` there is an automorphism `σ` of `G` that fixes the formal character of `V` and satisfies `ν
g ≤ ν' (σ g)`. Then the slope tuple of `V` for `ν` lies below that for `ν'` in the dominance order.

The automorphism may depend on `g`. The hypothesis is used for the sums of weights in `V`. -/
theorem dominates_slopeTuple_of_forall_exists_mulEquiv [CommGroup G] {M : Type x} [AddCommGroup M]
    [LinearOrder M] [IsOrderedAddMonoid M] {ν ν' : G →* Multiplicative M}
    (h : ∀ g, ∃ σ : MulAut G,
      MonoidAlgebra.mapDomain σ (formalCharacter k G V) = formalCharacter k G V ∧
        (ν g).toAdd ≤ (ν' (σ g)).toAdd) :
    Dominates (slopeTuple k G V ν) (slopeTuple k G V ν') := by
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace k G V
  rw [b.dominates_comoduleSlopeTuple_iff_majorizes hb]
  -- A symmetry `σ` of the formal character permutes the weights of the basis.
  have hperm (σ : MulAut G)
      (hσ : MonoidAlgebra.mapDomain σ (formalCharacter k G V) = formalCharacter k G V) :
      ∃ e : Equiv.Perm ι, ∀ i, wt (e i) = σ (wt i) := by
    refine b.exists_equiv_comoduleWeight_eq hb b hb σ.toEquiv fun g ↦ ?_
    have hg := congrArg (fun p : MonoidAlgebra ℤ G ↦ p.coeff (σ g)) hσ
    simp only [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective σ.injective,
      formalCharacter_coeff, Nat.cast_inj] at hg
    exact hg.symm
  refine ⟨le_antisymm ?_ ?_, fun r ↦ maxSubsetSum_le_iff.mpr fun s hs ↦ ?_⟩
  · -- The sum of all weights is fixed by `σ`, so it compares the totals,
    obtain ⟨σ, hσ, hle⟩ := h (∏ i, wt i)
    obtain ⟨e, he⟩ := hperm σ hσ
    simp only [map_prod, ← he, Equiv.prod_comp e fun i ↦ ν' (wt i), toAdd_prod] at hle
    exact hle
  · -- as does its inverse.
    obtain ⟨σ, hσ, hle⟩ := h (∏ i, wt i)⁻¹
    obtain ⟨e, he⟩ := hperm σ hσ
    simp only [map_inv, map_prod, ← he, Equiv.prod_comp e fun i ↦ ν' (wt i), toAdd_inv, toAdd_prod,
      neg_le_neg_iff] at hle
    exact hle
  · -- The sum of the weights in `s` is carried to the sum of the weights in `e '' s`.
    obtain ⟨σ, hσ, hle⟩ := h (∏ i ∈ s, wt i)
    obtain ⟨e, he⟩ := hperm σ hσ
    simp only [map_prod, ← he, toAdd_prod] at hle
    exact (hle.trans_eq (Finset.sum_map s e.toEmbedding fun i ↦ (ν' (wt i)).toAdd).symm).trans
      (sum_le_maxSubsetSum ((Finset.card_map _).trans hs))

end SlopeTuple

end TauCeti.Comodule
