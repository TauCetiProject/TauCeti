/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PermutationNetwork.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import TauCeti.Combinatorics.PermutationNetwork.Fiber
import TauCeti.GroupTheory.Perm.Toggle

/-!
# Rearrangeable networks of depth `2 n - 1`

Every finite set with at most `2 ^ n` points carries a rearrangeable permutation network of depth
`2 n - 1` with at most `2 ^ (n - 1)` switches in each layer: `2 n - 1` rounds of disjoint
transpositions, fixed in advance, give every permutation when the transpositions to be applied are
chosen suitably. When the number of points is `2 ^ n` this is the Beneš network.

The network is built recursively. The points are paired, with at most one left out, by an injective
map into `Y × ZMod 2`. Both the first and the last layer consist of the pairs, and between them two
networks for half the size run side by side on the two copies of `Y`. A permutation of `X` is
carried to a permutation of `Y × ZMod 2`, fixing the point left out, and this is halved by toggles
that fix the pair of that point
(`TauCeti.exists_toggle_mul_mul_toggle_mem_fiberSubgroup_of_apply_eq`).

## Main results

* `TauCeti.PermutationNetwork.exists_rearrangeable_length_eq`: the existence of these networks.

## References

* N. Pippenger, *Rearrangeable Circuit-Switching Networks*, Technical Report 92-14, Department of
  Computer Science, University of British Columbia, 1992, Theorem 2.1, for the
  recursive construction, with networks as directed acyclic graphs.
* R. Kannan, *The KR-Benes Network: A Control-Optimal Rearrangeable Permutation Network*, IEEE
  Transactions on Computers 54 (2005), 534–544, arXiv:cs/0309006, Section II, for the Beneš network.
-/

public section

open Equiv

namespace TauCeti

namespace PermutationNetwork

variable {X : Type*}

/-- A permutation of `Z` that maps the range of an embedding `ι : X ↪ Z` into itself, for `X`
finite, comes from a permutation of `X`. -/
private theorem exists_perm_apply_embedding_eq [Finite X] {Z : Type*} (ι : X ↪ Z) (τ : Perm Z)
    (hτ : ∀ x, τ (ι x) ∈ Set.range ι) : ∃ g : Perm X, ∀ x, ι (g x) = τ (ι x) := by
  choose g hg using hτ
  have hinj : Function.Injective g := fun x y h =>
    ι.injective (τ.injective (by rw [← hg, ← hg, h]))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), hg⟩

/-- Let `ι` embed `X` into `Y × ZMod 2`, missing at most one point. Every permutation of `X`,
extended by the identity outside `ι`, can be halved by toggles that map the range of `ι` into
itself. -/
private theorem exists_toggle_halving_mapsTo_range {Y : Type*} [Finite Y] {ι : X ↪ Y × ZMod 2}
    (hmiss : (Set.range ι)ᶜ.Subsingleton) (π : Perm X) :
    ∃ l r : Y → ZMod 2,
      (∀ x, toggle l (ι x) ∈ Set.range ι) ∧ (∀ x, toggle r (ι x) ∈ Set.range ι) ∧
      toggle r * π.viaEmbedding ι * toggle l ∈ fiberSubgroup Prod.snd := by
  by_cases h : ∃ q₀, q₀ ∉ Set.range ι
  · -- The toggles can be chosen to fix the missing point, so nothing else is mapped to it.
    obtain ⟨q₀, hq₀⟩ := h
    obtain ⟨l, r, hl, hr, h⟩ := exists_toggle_mul_mul_toggle_mem_fiberSubgroup_of_apply_eq
      (π.viaEmbedding_apply_of_notMem ι q₀ hq₀)
    have key {z : Y → ZMod 2} (hz : z q₀.1 = 0) (x : X) : toggle z (ι x) ∈ Set.range ι := by
      by_contra hx
      have hq : toggle z (ι x) = toggle z q₀ := (hmiss hx hq₀).trans (by simp [hz])
      exact hq₀ ⟨x, (toggle z).injective hq⟩
    exact ⟨l, r, key hl, key hr, h⟩
  · push Not at h
    obtain ⟨l, r, hlr⟩ := exists_toggle_mul_mul_toggle_mem_fiberSubgroup (π.viaEmbedding ι)
    exact ⟨l, r, fun _ => h _, fun _ => h _, hlr⟩

/-- Halving the permutations of a finite set `X` with at most `2 m` points. There are a layer `Λ`
and a partition of `X` into two parts with at most `m` points each such that every permutation of
`X` keeps the two parts after multiplication by a setting of `Λ` on each side. -/
private theorem exists_layer_halving [Fintype X] [DecidableEq X] {m : ℕ}
    (hX : Fintype.card X ≤ 2 * m) :
    ∃ (Λ : Finset (Finset X)) (κ : X → ZMod 2), IsLayer Λ ∧
      (∀ b, Fintype.card {x // κ x = b} ≤ m) ∧
      ∀ π : Perm X, ∃ g ∈ settings Λ, ∃ h ∈ settings Λ, g * π * h ∈ fiberSubgroup κ := by
  classical
  -- Pair the points of `X`, leaving out at most one of them.
  obtain ⟨k, hk, hXk, hkX⟩ : ∃ k ≤ m, Fintype.card X ≤ 2 * k ∧ 2 * k ≤ Fintype.card X + 1 :=
    ⟨(Fintype.card X + 1) / 2, by omega, by omega, by omega⟩
  obtain ⟨ι⟩ : Nonempty (X ↪ Fin k × ZMod 2) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hXk)
  have hmiss : (Set.range ι)ᶜ.Subsingleton := fun q hq q' hq' => by
    have hcard : (Finset.univ.map ι)ᶜ.card ≤ 1 := by
      rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        ZMod.card]
      omega
    exact Finset.card_le_one.mp hcard q (by simpa using hq) q' (by simpa using hq')
  let f (x : X) : Fin k := (ι x).1
  have hf (y : Fin k) : Finset.card {x | f x = y} ≤ 2 := by
    refine (Finset.card_le_card_of_injOn (fun x => (ι x).2) (t := Finset.univ) (by simp) ?_).trans
      (by simp [ZMod.card])
    intro x hx x' hx' h
    exact ι.injective (Prod.ext ((by simpa using hx : f x = y).trans
      (by simpa using hx' : f x' = y).symm) h)
  refine ⟨fiberLayer f, fun x => (ι x).2, isLayer_fiberLayer hf, fun b => ?_, fun π => ?_⟩
  · refine (Fintype.card_le_of_injective (fun x => f x.val) fun x y h => ?_).trans
      ((Fintype.card_fin k).trans_le hk)
    exact Subtype.ext (ι.injective (Prod.ext h (x.property.trans y.property.symm)))
  rw [settings_fiberLayer]
  obtain ⟨l, r, hl, hr, hlr⟩ := exists_toggle_halving_mapsTo_range hmiss π
  obtain ⟨g, hg⟩ := exists_perm_apply_embedding_eq ι (toggle r) hr
  obtain ⟨h, hh⟩ := exists_perm_apply_embedding_eq ι (toggle l) hl
  refine ⟨g, mem_fiberSubgroup.mpr fun x => ?_, h, mem_fiberSubgroup.mpr fun x => ?_,
    mem_fiberSubgroup.mpr fun x => ?_⟩
  · simp [f, hg]
  · simp [f, hh]
  · have := mem_fiberSubgroup.mp hlr (ι x)
    simpa [hg, hh, ← Perm.viaEmbedding_apply] using this

/-- **Rearrangeable networks of depth `2 n - 1`.** Every finite set with at most `2 ^ n` points
carries a rearrangeable network of depth `2 n - 1` whose layers have at most `2 ^ (n - 1)` switches
each. For `n = 0` this is the empty network on a set with at most one point. -/
theorem exists_rearrangeable_length_eq [Fintype X] [DecidableEq X] {n : ℕ}
    (hX : Fintype.card X ≤ 2 ^ n) :
    ∃ N : PermutationNetwork X, N.Rearrangeable ∧ N.length = 2 * n - 1 ∧
      ∀ Λ ∈ N, Λ.card ≤ 2 ^ (n - 1) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hX
    exact ⟨[], ⟨by simp, fun π => realises_nil_iff.mpr (Subsingleton.elim π 1)⟩, rfl, by simp⟩
  suffices ∃ N : PermutationNetwork X, N.Rearrangeable ∧ N.length = 2 * n - 1 by
    obtain ⟨N, hN, hlen⟩ := this
    refine ⟨N, hN, hlen, fun Λ hΛ => ?_⟩
    have := (hN.isLayer Λ hΛ).two_mul_card_le.trans hX
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ'] at this
    simpa using this
  induction n, hn using Nat.le_induction generalizing X with
  | base =>
    -- The only layer has all points of `X` in one switch, if there are two.
    refine ⟨[fiberLayer fun _ : X => ()], ⟨?_, fun π => ?_⟩, rfl⟩
    · simpa using isLayer_fiberLayer fun _ => (Finset.card_le_univ _).trans hX
    · rw [realises_singleton_iff, settings_fiberLayer, fiberSubgroup_eq_top]
      exact Subgroup.mem_top π
  | succ n hn ih =>
    obtain ⟨Λ, κ, hΛ, hκ, hπ⟩ := exists_layer_halving (hX.trans_eq (pow_succ' 2 n))
    -- Rearrangeable networks on the two parts, with their layers indexed by `Fin (2 n - 1)`.
    have hpart (b : ZMod 2) : ∃ M : Fin (2 * n - 1) → Finset (Finset {x // κ x = b}),
        Rearrangeable (List.ofFn M) := by
      obtain ⟨N, hN, hlen⟩ := ih (hκ b)
      rw [← hlen]
      exact ⟨N.get, by rwa [List.ofFn_get]⟩
    choose M hM using hpart
    have hMl (b : ZMod 2) (i : Fin (2 * n - 1)) : IsLayer (M b i) :=
      (hM b).isLayer _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    refine ⟨Λ :: (List.ofFn fun i => fiberUnion κ fun b => M b i) ++ [Λ], ⟨?_, fun π => ?_⟩, ?_⟩
    · simpa [or_imp, forall_and, hΛ] using fun i => isLayer_fiberUnion (hMl · i)
    · obtain ⟨g, hg, h, hh, hc⟩ := hπ π
      rw [List.cons_append, realises_cons_iff]
      refine ⟨g⁻¹, inv_mem hg, g * π, realises_append_iff.mpr ⟨g * π * h, ?_, h⁻¹,
        realises_singleton_iff.mpr (inv_mem hh), mul_inv_cancel_right _ h⟩, inv_mul_cancel_left g π⟩
      exact (realises_ofFn_fiberUnion_iff hMl).mpr ⟨hc, fun b => (hM b).realises _⟩
    · simp only [List.cons_append, List.length_cons, List.length_append, List.length_ofFn,
        List.length_nil]
      omega

end PermutationNetwork

end TauCeti
