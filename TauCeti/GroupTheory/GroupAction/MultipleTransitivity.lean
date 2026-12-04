/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Criteria for multiple transitivity

This file collects two criteria for an action to be multiply transitive, the elementwise form of
triple transitivity, and a consequence of double transitivity for the translates of a set.

The full permutation group of a type is `n`-pretransitive for every `n`
(`Equiv.Perm.isMultiplyPretransitive`). Hence so is every action whose permutation representation
`MulAction.toPermHom G α : G →* Equiv.Perm α` is surjective, that is, every action inducing all
permutations of `α`. For a Galois group acting on the embeddings of a field, this is the condition
that the Galois group is the full symmetric group on the embeddings.

A transitive action is doubly transitive as soon as the stabilizer of one point is transitive on
the other points. On `p + 1` points, `p` prime, a single element suffices: if it moves a point
that its `p`-th power fixes, then the orbit of that point under its powers has `p` points, which
are all the points but one. The remaining point is fixed, and its stabilizer is transitive on the
other points.

An action is `3`-pretransitive exactly when it carries any three distinct points to any three
distinct points, as Mathlib's `MulAction.is_two_pretransitive_iff` says for two points.

## Main results

* `MulAction.isMultiplyPretransitive_of_surjective_toPermHom`: an action inducing every
  permutation is `n`-pretransitive for every `n`.
* `MulAction.is_three_pretransitive_iff`: an action is `3`-pretransitive if and only if it moves
  any three distinct points to any three distinct points.
* `MulAction.exists_mem_smul_set_and_mem_smul_set`: in a `2`-pretransitive action, any two points
  lie in a common translate of any set with at least two points.
* `TauCeti.is_two_pretransitive_of_card_eq_succ_of_smul_ne`: a transitive action on `p + 1`
  points, `p` prime, is doubly transitive if some element `a` moves a point that `a ^ p` fixes.

## References

* H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 9.1, for double
  transitivity through a point stabilizer.
-/

public section

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α]

/-- An action inducing every permutation of `α` is `n`-pretransitive for every `n`. -/
theorem isMultiplyPretransitive_of_surjective_toPermHom
    (h : Function.Surjective (toPermHom G α)) (n : ℕ) : IsMultiplyPretransitive G α n := by
  rw [isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_smul_eq_embedding x y
  obtain ⟨g, rfl⟩ := h π
  exact ⟨g, Function.Embedding.ext fun i ↦ by
    simpa [smul_apply] using DFunLike.congr_fun hπ i⟩

/-- An action is `3`-pretransitive if and only if it can move any three distinct elements to any
three distinct elements. -/
@[to_additive /-- An additive action is `3`-pretransitive if and only if it can move any three
distinct elements to any three distinct elements. -/]
theorem is_three_pretransitive_iff :
    IsMultiplyPretransitive G α 3 ↔
      ∀ {a b c a' b' c' : α}, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
        ∃ g : G, g • a = a' ∧ g • b = b' ∧ g • c = c' := by
  refine ⟨fun _ a b c a' b' c' hab hac hbc hab' hac' hbc' ↦ ?_, fun H ↦ ⟨fun x y ↦ ?_⟩⟩
  · -- The two triples as embeddings of `Fin 3`; injectivity is checked index by index.
    let x : Fin 3 ↪ α := ⟨![a, b, c], by
      simp [Function.Injective, Fin.forall_fin_succ, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]⟩
    let y : Fin 3 ↪ α := ⟨![a', b', c'], by
      simp [Function.Injective, Fin.forall_fin_succ, hab', hac', hbc', hab'.symm, hac'.symm,
        hbc'.symm]⟩
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨g, DFunLike.congr_fun hg 0, DFunLike.congr_fun hg 1, DFunLike.congr_fun hg 2⟩
  · obtain ⟨g, h0, h1, h2⟩ := H (x.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (x.injective.ne (by decide : (0 : Fin 3) ≠ 2)) (x.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (y.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (y.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (y.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    refine ⟨g, Function.Embedding.ext fun i ↦ ?_⟩
    fin_cases i
    exacts [h0, h1, h2]

open scoped Pointwise in
/-- In a `2`-pretransitive action, any two points lie in a common translate of any set with at
least two points. -/
@[to_additive /-- In a `2`-pretransitive additive action, any two points lie in a common translate
of any set with at least two points. -/]
theorem exists_mem_smul_set_and_mem_smul_set [IsMultiplyPretransitive G α 2] {s : Set α}
    (hs : s.Nontrivial) (x y : α) : ∃ g : G, x ∈ g • s ∧ y ∈ g • s := by
  obtain ⟨b, hb, c, hc, hbc⟩ := hs
  obtain rfl | hxy := eq_or_ne x y
  · have := isPretransitive_of_is_two_pretransitive (G := G) (α := α)
    obtain ⟨g, rfl⟩ := exists_smul_eq G b x
    exact ⟨g, Set.smul_mem_smul_set hb, Set.smul_mem_smul_set hb⟩
  · obtain ⟨g, rfl, rfl⟩ := is_two_pretransitive_iff.mp ‹_› hbc hxy
    exact ⟨g, Set.smul_mem_smul_set hb, Set.smul_mem_smul_set hc⟩

end MulAction

namespace TauCeti

open _root_.MulAction

/-- **Double transitivity in degree `p + 1`.** Let a group `G` act transitively on `p + 1` points,
`p` prime. If some element `a` of `G` moves a point `y` that `a ^ p` fixes, then the action of `G`
is doubly transitive.

For a group of permutations containing a cycle with a unique fixed point, of any length, see
`TauCeti.is_two_pretransitive_of_isCycle_mem_of_existsUnique_fixedPoint`. The present statement
is about an arbitrary action, which need not be faithful, and asks only for the period of one
moved point. -/
theorem is_two_pretransitive_of_card_eq_succ_of_smul_ne
    {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card X = p + 1)
    {a : G} {y : X} (hy : a ^ p • y = y) (hay : a • y ≠ y) :
    IsMultiplyPretransitive G X 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  -- The orbit of `y` under the powers of `a` has `p` points, so `a` fixes the remaining point `x`.
  set O := orbit (Subgroup.zpowers a) y
  have hO : O.ncard = p := by
    rw [← Nat.card_coe_set_eq, natCard_orbit_zpowers,
      Function.minimalPeriod_eq_prime (isPeriodicPt_smul_iff.mpr hy) hay]
  have hOc := Set.ncard_add_ncard_compl O
  obtain ⟨x, hxO⟩ := Set.nonempty_of_ncard_ne_zero (s := Oᶜ) (by omega)
  have haxO : a • x ∈ Oᶜ := fun h ↦ hxO <| by
    rw [← orbit_eq_iff, ← orbit_smul (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) x]
    exact orbit_eq_iff.mpr h
  have hx : a • x = x := (Set.ncard_le_one_iff).mp (by omega) haxO hxO
  have hax : a ∈ stabilizer G x := mem_stabilizer_iff.mpr hx
  have hyx : y ∈ SubMulAction.ofStabilizer G x :=
    (SubMulAction.mem_ofStabilizer_iff G x).mpr fun h ↦ hay (h ▸ hx)
  -- The element `a` of the stabilizer of `x` moves the point `y` of the complement of `x`, which
  -- has `p` points, and `a ^ p` fixes it: the stabilizer of `x` is transitive on this complement.
  have hY : Nat.card (SubMulAction.ofStabilizer G x) = p := by
    rw [SubMulAction.nat_card_ofStabilizer_eq, hcard, Nat.add_sub_cancel]
  have : IsPretransitive (stabilizer G x) (SubMulAction.ofStabilizer G x) :=
    isPretransitive_of_prime_natCard_of_smul_ne (hY ▸ hp) (g := ⟨a, hax⟩) (x := ⟨y, hyx⟩)
      (Subtype.ext (by
        rw [hY, SubMulAction.val_smul, subgroup_smul_def, Subgroup.coe_pow, hy]))
      fun h ↦ hay (by
        simpa only [SubMulAction.val_smul, subgroup_smul_def] using congrArg Subtype.val h)
  exact SubMulAction.ofStabilizer.isMultiplyPretransitive.mpr (is_one_pretransitive_iff.mpr this)

end TauCeti
