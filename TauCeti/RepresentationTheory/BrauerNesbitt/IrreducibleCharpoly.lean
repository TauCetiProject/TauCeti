/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Semisimple
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Factoring characteristic polynomials of representations into irreducible ones

Let `G` be a monoid and `k` a field. A finite-dimensional representation `ρ` of `G` over `k` has a
characteristic polynomial function `g ↦ (ρ g).charpoly`, an element of the monoid `G → k[X]`.
`Representation.irreducibleCharpolys k G` is the set of these functions for irreducible `ρ`.

* `Representation.exists_multiset_prod_eq_charpoly`: every characteristic polynomial function is a
  product of irreducible ones.
* `Representation.exists_isSemisimpleRepresentation_charpoly_eq_prod`: every product of irreducible
  ones is the characteristic polynomial function of a semisimple representation.
* `Representation.multiset_eq_of_prod_eq_of_mem_irreducibleCharpolys`: the factorization is
  unique. This is a form of the Brauer–Nesbitt theorem: the multiset of factors records the
  composition factors of `ρ`, so multisets can be used to compute with semisimple representations in
  arbitrary characteristic.
-/

public section

open Polynomial Module

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

variable (k G) in
/-- The characteristic polynomial functions `g ↦ (ρ g).charpoly` of the irreducible
finite-dimensional representations `ρ` of `G` over `k`. The representations are taken on the spaces
`Fin n → k`; `Representation.charpoly_mem_irreducibleCharpolys` covers all others. -/
def irreducibleCharpolys : Set (G → k[X]) :=
  {P | ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)),
    ρ.IsIrreducible ∧ (fun g ↦ (ρ g).charpoly) = P}

/-- Membership in the set of irreducible characteristic polynomial functions. -/
theorem mem_irreducibleCharpolys_iff {P : G → k[X]} :
    P ∈ irreducibleCharpolys k G ↔ ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)),
      ρ.IsIrreducible ∧ (fun g ↦ (ρ g).charpoly) = P :=
  Iff.rfl

/-- The characteristic polynomial function of an irreducible finite-dimensional representation,
on any space, is irreducible. -/
theorem charpoly_mem_irreducibleCharpolys (ρ : Representation k G V) [h : ρ.IsIrreducible] :
    (fun g ↦ (ρ g).charpoly) ∈ irreducibleCharpolys k G :=
  let e := ρ.transportEquiv (finBasis k V).equivFun
  ⟨_, _, e.isIrreducible h, funext fun g ↦ (e.charpoly_apply_eq g).symm⟩

/-- An irreducible characteristic polynomial function has monic values. -/
theorem monic_of_mem_irreducibleCharpolys {P : G → k[X]} (hP : P ∈ irreducibleCharpolys k G)
    (g : G) : (P g).Monic := by
  obtain ⟨n, ρ, -, rfl⟩ := hP
  exact LinearMap.charpoly_monic _

/-- An irreducible characteristic polynomial function has values of positive degree. -/
theorem natDegree_pos_of_mem_irreducibleCharpolys {P : G → k[X]}
    (hP : P ∈ irreducibleCharpolys k G) (g : G) : 0 < (P g).natDegree := by
  obtain ⟨n, ρ, h, rfl⟩ := hP
  have := h.nontrivial
  simpa only [LinearMap.charpoly_natDegree] using finrank_pos (R := k) (M := Fin n → k)

/-- **Factorization into irreducibles.** The characteristic polynomial function of a
finite-dimensional representation is a product of irreducible ones. -/
theorem exists_multiset_prod_eq_charpoly (ρ : Representation k G V) :
    ∃ s : Multiset (G → k[X]), (∀ P ∈ s, P ∈ irreducibleCharpolys k G) ∧
      s.prod = fun g ↦ (ρ g).charpoly := by
  induction h : finrank k V using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    subst h
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨0, by simp, funext fun g ↦ by
        simp [LinearMap.charpoly_eq_one_of_subsingleton]⟩
    by_cases hρ : ρ.IsIrreducible
    · exact ⟨{fun g ↦ (ρ g).charpoly},
        by simpa using charpoly_mem_irreducibleCharpolys ρ, by simp⟩
    -- A proper nonzero invariant subspace splits the characteristic polynomial.
    obtain ⟨U, hU, hbot, htop⟩ :
        ∃ U : Submodule k V, (∀ g, U ≤ U.comap (ρ g)) ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
      by_contra! H
      refine hρ ⟨fun τ ↦ or_iff_not_imp_left.mpr fun hτ ↦ ?_⟩
      exact Subrepresentation.toSubmodule_injective <|
        H _ (fun g _ hv ↦ τ.apply_mem_toSubmodule g hv)
          fun h ↦ hτ (Subrepresentation.toSubmodule_injective h)
    obtain ⟨s, hs, hs'⟩ := ih _ (Submodule.finrank_lt htop) (ρ.subrepresentation U hU) rfl
    have hlt : finrank k (V ⧸ U) < finrank k V := by
      have := U.finrank_quotient_add_finrank
      have := U.one_le_finrank_iff.mpr hbot
      omega
    obtain ⟨t, ht, ht'⟩ := ih _ hlt (ρ.quotient U hU) rfl
    refine ⟨s + t, fun P hP ↦ (Multiset.mem_add.mp hP).elim (hs P) (ht P), ?_⟩
    rw [Multiset.prod_add, hs', ht']
    exact funext fun g ↦ (charpoly_apply_eq_subrepresentation_mul_quotient ρ U hU g).symm

/-- A product of irreducible characteristic polynomial functions is realized by a semisimple
representation, all of whose irreducible constituents have their functions among the factors. -/
private theorem exists_realization (s : Multiset (G → k[X]))
    (hs : ∀ P ∈ s, P ∈ irreducibleCharpolys k G) :
    ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsSemisimpleRepresentation ∧
      (fun g ↦ (ρ g).charpoly) = s.prod ∧
      ∀ (m : ℕ) (σ : Representation k G (Fin m → k)), σ.IsIrreducible →
        ∀ f : IntertwiningMap σ ρ, f ≠ 0 → (fun g ↦ (σ g).charpoly) ∈ s := by
  induction s using Multiset.induction_on with
  | empty =>
    have : Subsingleton (Subrepresentation (1 : Representation k G (Fin 0 → k))) :=
      Subrepresentation.toSubmodule_injective.subsingleton
    refine ⟨0, 1, Subsingleton.instComplementedLattice, funext fun g ↦ ?_,
      fun m σ _ f hf ↦ (hf ?_).elim⟩
    · simp [LinearMap.charpoly_eq_one_of_subsingleton]
    · ext v i; exact i.elim0
  | cons P s ih =>
    obtain ⟨n, ρ, hρ, hρs, hρf⟩ := ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
    obtain ⟨m, τ, hτ, rfl⟩ := hs P (Multiset.mem_cons_self P s)
    let e := (τ.prod ρ).transportEquiv (finBasis k _).equivFun
    have : τ.IsSemisimpleRepresentation := inferInstance
    refine ⟨_, _, e.isSemisimpleRepresentation_iff.mp inferInstance, funext fun g ↦ ?_,
      fun l σ hσ f hf ↦ ?_⟩
    · rw [← e.charpoly_apply_eq, charpoly_prod_apply, Multiset.prod_cons, ← hρs, Pi.mul_apply]
    · let f' := e.symm.toIntertwiningMap.comp f
      by_cases h₁ : (IntertwiningMap.fst k τ ρ).comp f' = 0
      · refine Multiset.mem_cons_of_mem (hρf l σ hσ ((IntertwiningMap.snd k τ ρ).comp f') ?_)
        refine fun h₂ ↦ hf (IntertwiningMap.ext (LinearMap.ext fun v ↦ e.symm.injective ?_))
        exact Prod.ext (by simpa [f'] using DFunLike.congr_fun h₁ v)
          (by simpa [f'] using DFunLike.congr_fun h₂ v)
      · obtain ⟨φ⟩ := IsIrreducible.nonempty_equiv_of_ne_zero _ h₁
        rw [show (fun g ↦ (σ g).charpoly) = fun g ↦ (τ g).charpoly from funext φ.charpoly_apply_eq]
        exact Multiset.mem_cons_self _ s

/-- Every product of irreducible characteristic polynomial functions is the characteristic
polynomial function of a semisimple representation. -/
theorem exists_isSemisimpleRepresentation_charpoly_eq_prod (s : Multiset (G → k[X]))
    (hs : ∀ P ∈ s, P ∈ irreducibleCharpolys k G) :
    ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsSemisimpleRepresentation ∧
      (fun g ↦ (ρ g).charpoly) = s.prod := by
  obtain ⟨n, ρ, hρ, h, -⟩ := exists_realization s hs
  exact ⟨n, ρ, hρ, h⟩

/-- **Uniqueness of the factorization into irreducibles.** Two multisets of irreducible
characteristic polynomial functions with the same product are equal. -/
theorem multiset_eq_of_prod_eq_of_mem_irreducibleCharpolys {s t : Multiset (G → k[X])}
    (hs : ∀ P ∈ s, P ∈ irreducibleCharpolys k G) (ht : ∀ P ∈ t, P ∈ irreducibleCharpolys k G)
    (h : s.prod = t.prod) : s = t := by
  classical
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    refine (Multiset.eq_zero_of_forall_notMem fun P hP ↦ ?_).symm
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hP
    have h₁ : P 1 * t.prod 1 = 1 := by simpa using (congrFun h 1).symm
    have h₂ := (monic_of_mem_irreducibleCharpolys (ht P hP) 1).eq_one_of_isUnit
      (.of_mul_eq_one _ h₁)
    simpa [h₂] using natDegree_pos_of_mem_irreducibleCharpolys (ht P hP) 1
  | cons P s ih =>
    -- The irreducible representation of `P` maps nontrivially to the realization of `t`.
    have hP : P ∈ t := by
      obtain ⟨n, ρ, hρ, hρs, -⟩ := exists_realization s
        fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
      obtain ⟨m, τ, hτ, hτt, hτf⟩ := exists_realization t ht
      obtain ⟨l, σ, hσ, rfl⟩ := hs P (Multiset.mem_cons_self P s)
      obtain ⟨e⟩ := nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation (σ.prod ρ) τ
        fun g ↦ by
          rw [charpoly_prod_apply, congrFun hτt g, ← h, Multiset.prod_cons, ← hρs, Pi.mul_apply]
      refine hτf l σ hσ (e.toIntertwiningMap.comp (IntertwiningMap.inl k σ ρ)) fun h₀ ↦ ?_
      have := hσ.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin l → k)
      have h₁ : e (v, 0) = e 0 := by simpa using DFunLike.congr_fun h₀ v
      exact hv (congrArg Prod.fst (e.injective h₁))
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hP
    rw [ih (fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ))
      (fun Q hQ ↦ ht Q (Multiset.mem_cons_of_mem hQ))]
    refine funext fun g ↦ mul_left_cancel₀
      (monic_of_mem_irreducibleCharpolys (ht P hP) g).ne_zero ?_
    simpa using congrFun h g

end Representation
