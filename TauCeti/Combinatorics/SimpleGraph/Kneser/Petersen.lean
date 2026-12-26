/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
import TauCeti.Combinatorics.SimpleGraph.Cayley.Sabidussi
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Automorphisms of the Petersen graph

The Petersen graph `KG(5, 2)` has as vertices the `2`-subsets of `Fin 5`, two of them adjacent
when they are disjoint. Every permutation `σ` of `Fin 5` induces an automorphism
`σ.kneserGraphIso 2`, and these are all of them: the map `σ ↦ σ.kneserGraphIso 2` is a bijection
from `Sym(5)` onto the automorphism group, which therefore has order `120`. Injectivity holds
because distinct points have distinct stars; surjectivity because an automorphism permutes the
cocliques of size four, which are the five stars `TauCeti.kneserStar 2 a`
(`TauCeti.exists_subset_kneserStar_two`), and the induced permutation of `Fin 5` gives the
automorphism back.

Consequently the Petersen graph is not a Cayley graph: a group of order `10` has an element of
order `2`, whose left multiplication would be a fixed-point-free automorphism of order `2`, while
every involution `σ` of `Fin 5` fixes the vertex `{a, σ a}` for a point `a` it moves.

## Main results

* `TauCeti.card_kneserStar_two_fin_five`: the stars of the Petersen graph have four vertices.
* `TauCeti.exists_eq_kneserStar_of_isIndepSet_petersenGraph`: the cocliques of size four of the
  Petersen graph are the stars.
* `TauCeti.card_aut_petersenGraph`: the automorphism group of the Petersen graph has order `120`,
  and `σ ↦ σ.kneserGraphIso 2` is a bijection from the permutations of `Fin 5` onto it.
* `TauCeti.not_exists_iso_mulCayley_petersenGraph`: the Petersen graph is not isomorphic to a
  Cayley graph of any group.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Lemma 3.1.3, p. 35, and §4.4, pp. 64–65.

The proofs follow B. Braams, `lean-ASGT`, `ASGT/GraphSymmetryAndCayleyGraphs/Cayley.lean`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Finset SimpleGraph

namespace TauCeti

/-- The star of a point of `Fin 5` has four vertices of the Petersen graph. -/
theorem card_kneserStar_two_fin_five (a : Fin 5) : #(kneserStar 2 a) = 4 := by
  rw [card_kneserStar one_le_two]
  rfl

/-- The cocliques of size four of the Petersen graph are the five stars: four pairwise
intersecting `2`-subsets of `Fin 5` share a point. -/
theorem exists_eq_kneserStar_of_isIndepSet_petersenGraph
    {S : Finset {s : Finset (Fin 5) | s.card = 2}} (hS : petersenGraph.IsIndepSet (S : Set _))
    (hcard : #S = 4) : ∃ a, S = kneserStar 2 a := by
  obtain ⟨a, ha⟩ := exists_subset_kneserStar_two hS hcard.ge
  exact ⟨a, eq_of_subset_of_card_le ha (by rw [hcard, card_kneserStar_two_fin_five])⟩

/-- An automorphism of the Petersen graph maps every star onto a star. -/
private theorem exists_map_kneserStar_eq (e : petersenGraph ≃g petersenGraph) (a : Fin 5) :
    ∃ b : Fin 5, (kneserStar 2 a).map e.toEquiv.toEmbedding = kneserStar 2 b := by
  have hS := isIndepSet_kneserStar (k := 2) a
  refine exists_eq_kneserStar_of_isIndepSet_petersenGraph (fun x hx y hy hxy hadj ↦ ?_)
    (by rw [card_map, card_kneserStar_two_fin_five])
  rw [mem_coe, mem_map] at hx hy
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact hS hx hy (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)

/-- The automorphisms induced by permutations of `Fin 5` are pairwise distinct: the
automorphism induced by `σ` maps the star of `a` onto the star of `σ a`. -/
private theorem injective_kneserGraphIso :
    Function.Injective (fun σ : Equiv.Perm (Fin 5) ↦ σ.kneserGraphIso 2) := by
  intro σ τ h
  -- `h` is the equality of the two automorphisms, up to beta reduction.
  replace h : σ.kneserGraphIso 2 = τ.kneserGraphIso 2 := h
  ext a : 1
  refine kneserStar_injective (α := Fin 5) one_le_two (by decide) (Finset.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := (σ.kneserGraphIso 2).surjective x
  have hσ : σ.kneserGraphIso 2 y ∈ kneserStar 2 (σ a) ↔ y ∈ kneserStar 2 a := by simp
  have hτ : τ.kneserGraphIso 2 y ∈ kneserStar 2 (τ a) ↔ y ∈ kneserStar 2 a := by simp
  rw [hσ, h, hτ]

/-- Every automorphism of the Petersen graph is induced by a permutation of `Fin 5`. -/
private theorem surjective_kneserGraphIso :
    Function.Surjective (fun σ : Equiv.Perm (Fin 5) ↦ σ.kneserGraphIso 2) := by
  intro e
  choose f hf using exists_map_kneserStar_eq e
  have hinj : Function.Injective f := fun a b h ↦
    kneserStar_injective (α := Fin 5) one_le_two (by decide)
      (Finset.map_injective e.toEquiv.toEmbedding (by rw [hf, hf, h]))
  let σ := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨σ, RelIso.ext fun x ↦ Subtype.ext (Finset.ext fun b ↦ ?_)⟩
  obtain ⟨a, rfl⟩ := σ.surjective b
  -- Both sides say that `x` lies in the star of `a`.
  have h1 : σ.kneserGraphIso 2 x ∈ kneserStar 2 (σ a) ↔ x ∈ kneserStar 2 a := by simp
  have h2 : e x ∈ kneserStar 2 (f a) ↔ x ∈ kneserStar 2 a := by
    rw [← hf a, ← e.coe_toEmbedding, mem_map' e.toEquiv.toEmbedding]
  rw [mem_kneserStar] at h1 h2
  exact h1.trans h2.symm

/-- **The automorphism group of the Petersen graph** has order `120`, and every automorphism is
induced by a unique permutation of `Fin 5` (Godsil–Royle, §4.4). -/
theorem card_aut_petersenGraph : Nat.card (petersenGraph ≃g petersenGraph) = 120 ∧
    Function.Bijective (fun σ : Equiv.Perm (Fin 5) ↦ σ.kneserGraphIso 2) := by
  have hb : Function.Bijective (fun σ : Equiv.Perm (Fin 5) ↦ σ.kneserGraphIso 2) :=
    ⟨injective_kneserGraphIso, surjective_kneserGraphIso⟩
  refine ⟨?_, hb⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rfl

/-- Every automorphism of the Petersen graph whose square is the identity fixes a vertex. -/
private theorem exists_apply_eq_self_of_mul_self_eq_one (e : petersenGraph ≃g petersenGraph)
    (he : e * e = 1) : ∃ x, e x = x := by
  obtain ⟨σ, rfl⟩ := surjective_kneserGraphIso e
  have hσ : σ * σ = 1 := by
    apply injective_kneserGraphIso
    simpa only [Equiv.kneserGraphIso_mul, Equiv.kneserGraphIso_one] using he
  by_cases h : σ = 1
  · exact ⟨⟨{0, 1}, by decide⟩, by simp [h]⟩
  · obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
      by_contra! hh
      exact h (Equiv.ext hh)
    have haa : σ (σ a) = a := congrArg (fun τ : Equiv.Perm (Fin 5) ↦ τ a) hσ
    refine ⟨⟨{a, σ a}, card_pair ha.symm⟩, Subtype.ext ?_⟩
    simp [haa, pair_comm]

/-- **The Petersen graph is not a Cayley graph** (Godsil–Royle, Lemma 3.1.3): it is not
isomorphic to the Cayley graph `mulCayley S` of any group with respect to any subset `S`. -/
theorem not_exists_iso_mulCayley_petersenGraph :
    ¬ ∃ (Γ' : Type*) (_ : Group Γ') (S : Set Γ'), Nonempty (mulCayley S ≃g petersenGraph) := by
  rintro ⟨Γ', _, S, ⟨f⟩⟩
  have : Finite Γ' := Finite.of_injective f f.injective
  have hc : Nat.card Γ' = 10 := by
    rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card, petersenGraph_card.1]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Γ') 2 (by rw [hc]; decide)
  have hgg : g * g = 1 := by simpa only [hg, pow_two] using pow_orderOf_eq_one g
  have hg₁ : g ≠ 1 := fun h ↦ by simp [h] at hg
  -- Left multiplication by `g`, carried over to the Petersen graph.
  let e := f.symm.trans ((mulLeftIso S g).trans f)
  have he (x : {s : Finset (Fin 5) | s.card = 2}) : e x = f (g * f.symm x) := by
    simp only [e, RelIso.trans_apply, mulLeftIso_apply]
  have he₂ : e * e = 1 := RelIso.ext fun x ↦ by
    rw [RelIso.mul_apply, he, he, RelIso.symm_apply_apply, ← mul_assoc, hgg, one_mul,
      RelIso.apply_symm_apply, RelIso.one_apply]
  obtain ⟨x, hx⟩ := exists_apply_eq_self_of_mul_self_eq_one e he₂
  have hx' : g * f.symm x = 1 * f.symm x := f.injective (by
    rw [one_mul, RelIso.apply_symm_apply]
    exact (he x).symm.trans hx)
  exact hg₁ (mul_right_cancel hx')

end TauCeti
