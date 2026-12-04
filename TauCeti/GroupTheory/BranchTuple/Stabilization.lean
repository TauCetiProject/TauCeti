/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.GroupTheory.BranchTuple.Extraction
public import TauCeti.GroupTheory.Nonsplitting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.OrderIsoNat
import TauCeti.Algebra.Group.Conj

/-!
# Stabilization of braid orbits with a fixed generated subgroup

Let `c` be a nonsplitting conjugacy class of a finite group `G` and `S = ⊔ₙ c^n / B_n` its
braid-orbit monoid, whose elements of length `n` are the connected components of the Hurwitz space
`Hur_n` of `G`-covers of the disc with `n` branch points and monodromy in `c`. For a subgroup `H`
of `G`, the *exact-image stratum* `S_n(H)` (`TauCeti.BraidOrbitMonoid.stratum H n`) consists of the
braid orbits of length `n` whose entries generate exactly `H`. These strata partition the elements
of each length.

Left multiplication by the generator `[g]` of a member `g` of `c` lying in `H`, that is gluing a
branch point with monodromy `g` on the left, maps `S_n(H)` into `S_(n+1)(H)`. This file proves that
these maps stabilize:

* they are onto once `n ≥ d · |c|`, `d` being the order of the members of `c`: a long tuple can
  be braided to start with any member of `c` lying in the subgroup its entries generate, keeping
  the generated subgroup of the rest;
* consequently the finite cardinalities `|S_n(H)|` are eventually constant, and there is one
  threshold `N`, depending only on `(G, c)`, beyond which every power `[g]^m` maps `S_n(H)`
  bijectively onto `S_(n+m)(H)`, for every `H` and every member `g` of `c` in `H`;
* for `g, g'` in `c ∩ H` and `g ^ m = 1`, the blocks `[g]^m` and `[g']^m` act identically on
  `S_n(H)`, for every `n`.

The constant blocks `[g]^d` have ordered product one and are central; their sum over `g ∈ c` is
the stabilization element `U` of the component ring of Ellenberg, Venkatesh and Westerland. The
last two facts say that on the stratum of exact image `H` the part of `U` that keeps the stratum is
`|c ∩ H|` times one bijection `S_n(H) → S_(n+d)(H)` for large `n`, which is what makes `U` an
isomorphism on components in high degree when `|G|` is invertible.

## Main definitions

* `TauCeti.BraidOrbitMonoid.stratum H n`: the elements of length `n` generating exactly `H`;
  `TauCeti.BraidOrbitMonoid.mem_stratum_self`: every element lies in one stratum.

## Main results

* `TauCeti.BraidOrbitMonoid.of_pow_mul_eq_of_pow_mul`: for a nonsplitting class, constant blocks
  `[g]^m` and `[g']^m` of product one agree in front of any `y` whose entries generate a subgroup
  containing `g` and `g'`.
* `TauCeti.BraidOrbitMonoid.exists_eq_of_mul` and `TauCeti.BraidOrbitMonoid.exists_eq_of_pow_mul`:
  an element of length `n + m`, `n ≥ d · |c|`, is `[g]^m y` for any member `g` of `c` lying in the
  subgroup it generates, with `y` generating the same subgroup.
* `TauCeti.BraidOrbitMonoid.mapsTo_of_pow_mul_stratum` and
  `TauCeti.BraidOrbitMonoid.surjOn_of_pow_mul_stratum`: `[g]^m` maps `S_n(H)` into, and for
  `n ≥ d · |c|` onto, `S_(n+m)(H)`.
* `TauCeti.BraidOrbitMonoid.exists_bijOn_of_pow_mul_stratum`: beyond a threshold depending only on
  `(G, c)`, these maps are bijections.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen-Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), Proposition 3.4 and
  Lemma 3.5.
-/

public section

namespace TauCeti

namespace BraidOrbitMonoid

open Finset

variable {G : Type*} [Group G]

/-! ### Exact-image strata -/

section Stratum

variable {c : Set G}

/-- The exact-image stratum `S_n(H)` of the braid-orbit monoid: the elements of length `n` whose
entries generate exactly the subgroup `H`. For a conjugation-invariant `c` these are the braid
orbits of `c`-valued tuples of length `n` generating `H`. -/
def stratum (H : Subgroup G) (n : ℕ) : Set (BraidOrbitMonoid c) :=
  {x | length x = n ∧ generated x = H}

@[simp]
theorem mem_stratum {H : Subgroup G} {n : ℕ} {x : BraidOrbitMonoid c} :
    x ∈ stratum H n ↔ length x = n ∧ generated x = H :=
  Iff.rfl

/-- Every element lies in the stratum of its length and generated subgroup, so the strata of
length `n` cover, and being disjoint partition, the elements of length `n`. -/
theorem mem_stratum_self (x : BraidOrbitMonoid c) : x ∈ stratum (generated x) (length x) :=
  ⟨rfl, rfl⟩

/-- For finite `c` every stratum is finite. -/
theorem finite_stratum [Finite c] (H : Subgroup G) (n : ℕ) :
    (stratum H n : Set (BraidOrbitMonoid c)).Finite :=
  (finite_setOf_length_eq n).subset fun _ hx ↦ hx.1

/-- Prepending `m` copies of an entry `a` lying in `H` maps the stratum `S_n(H)` into
`S_(n+m)(H)`. -/
theorem mapsTo_of_pow_mul_stratum {H : Subgroup G} {a : c} (ha : (a : G) ∈ H) (n m : ℕ) :
    Set.MapsTo (PresentedMonoid.of (HurwitzRel c) a ^ m * ·) (stratum H n) (stratum H (n + m)) :=
  fun y ⟨hy, hyH⟩ ↦ by
    refine ⟨by simp [hy, add_comm], ?_⟩
    rw [generated_mul, hyH, sup_eq_right]
    exact (generated_pow_le _ m).trans (by simpa [Subgroup.closure_le] using ha)

end Stratum

/-! ### Extraction relative to the generated subgroup -/

variable {c : ConjClasses G}

/-- **Constant blocks agree on a stratum.** Let `c` be a nonsplitting class, let `g, g' ∈ c` lie in
the subgroup generated by the entries of `y`, and let `g ^ m = 1`. Then `[g]^m y = [g']^m y`:
nonsplitting makes `g` and `g'` conjugate in that subgroup, and the block `[g]^m` of product one
absorbs such a conjugation. -/
theorem of_pow_mul_eq_of_pow_mul (hc : c.IsNonsplitting) {g g' : c.carrier} {m : ℕ}
    (hm : (g : G) ^ m = 1) {y : BraidOrbitMonoid c.carrier} (hg : (g : G) ∈ generated y)
    (hg' : (g' : G) ∈ generated y) :
    PresentedMonoid.of (HurwitzRel c.carrier) g ^ m * y =
      PresentedMonoid.of (HurwitzRel c.carrier) g' ^ m * y := by
  obtain ⟨h, hh, hgg'⟩ := hc.exists_mem_conj_eq g.property g'.property hg hg'
  have := conj_mul_eq_mul_of_mem_generated (fun h _ hx ↦ ConjClasses.conj_mem_carrier hx h)
    (x := PresentedMonoid.of (HurwitzRel c.carrier) g ^ m) (by simp [hm]) hh
  rwa [map_pow, conj_of, show (⟨h * g * h⁻¹, _⟩ : c.carrier) = g' from Subtype.ext hgg',
    eq_comm] at this

/-- **Extracting a member of a nonsplitting class.** Let `c` be a nonsplitting class of a finite
group, and let `x` have length `n + 1` with `n ≥ d · |c|`, `d` the order of the members of `c`.
Every member `g` of `c` lying in the subgroup generated by the entries of `x` can be moved to the
front: `x = [g] y`, where `y` has length `n` and generates the same subgroup as `x`. -/
theorem exists_eq_of_mul [Finite G] (hc : c.IsNonsplitting) {n : ℕ}
    {x : BraidOrbitMonoid c.carrier} (hx : length x = n + 1) {g : c.carrier}
    (hg : (g : G) ∈ generated x) (hn : orderOf (g : G) * Nat.card c.carrier ≤ n) :
    ∃ y, length y = n ∧ generated y = generated x ∧
      x = PresentedMonoid.of (HurwitzRel c.carrier) g * y := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcc : ∀ h : G, ∀ x ∈ c.carrier, h * x * h⁻¹ ∈ c.carrier :=
    fun h _ hx ↦ ConjClasses.conj_mem_carrier hx h
  set o : c.carrier → BraidOrbitMonoid c.carrier := PresentedMonoid.of (HurwitzRel c.carrier)
  obtain ⟨r, t, rfl⟩ := exists_ofTuple_eq x
  rw [length_ofTuple] at hx
  subst hx
  -- By the pigeonhole principle some entry `a` occurs more than `d` times.
  obtain ⟨a, ha⟩ : ∃ a : c.carrier, orderOf (g : G) < #{i | t i = a} := by
    refine Fintype.exists_lt_card_fiber_of_mul_lt_card t ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, mul_comm]
    omega
  obtain ⟨z, hz⟩ := exists_ofTuple_eq_pow_mul hcc t a ha
  rw [hz] at hg ⊢
  have hgen : generated (o a * z) = generated (o a ^ (orderOf (g : G) + 1) * z) := by
    simp only [generated_mul, generated_pow _ (Nat.succ_ne_zero _), o]
  -- Nonsplitting makes `a` conjugate to `g` in the generated subgroup.
  have haH : (a : G) ∈ generated (o a ^ (orderOf (g : G) + 1) * z) := by
    rw [← hgen, generated_mul, generated_of]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure rfl)
  obtain ⟨h, hh, hag⟩ := hc.exists_mem_conj_eq a.property g.property haH hg
  have hd : orderOf (a : G) = orderOf (g : G) := by
    rw [← hag, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
  have hT := of_pow_succ_mul_eq_of_mul hcc (a := a) (b := g)
    (by rw [← hd]; exact pow_orderOf_eq_one _) (orderOf_pos _).ne' (hgen ▸ hh) hag
  refine ⟨o g ^ (orderOf (g : G) - 1) * (o a * z), ?_, ?_, hT⟩
  · have hlen := congrArg length hz
    rw [length_ofTuple] at hlen
    simp only [length_mul, length_pow, length_of, o] at hlen ⊢
    have := orderOf_pos (g : G)
    rw [Nat.sub_mul, one_mul, mul_one]
    omega
  · rw [generated_mul, hgen, sup_eq_right]
    refine (generated_pow_le _ _).trans ?_
    rwa [generated_of, Subgroup.closure_le, Set.singleton_subset_iff]

/-- **Extracting a constant block.** Let `c` be a nonsplitting class of a finite group, and let `x`
have length `n + m` with `n ≥ d · |c|`, `d` the order of the members of `c`. For every member `g`
of `c` lying in the subgroup generated by the entries of `x`, `x = [g]^m y`, where `y` has length
`n` and generates the same subgroup as `x`. -/
theorem exists_eq_of_pow_mul [Finite G] (hc : c.IsNonsplitting) {n : ℕ} {g : c.carrier}
    (hn : orderOf (g : G) * Nat.card c.carrier ≤ n) :
    ∀ (m : ℕ) {x : BraidOrbitMonoid c.carrier}, length x = n + m → (g : G) ∈ generated x →
      ∃ y, length y = n ∧ generated y = generated x ∧
        x = PresentedMonoid.of (HurwitzRel c.carrier) g ^ m * y
  | 0, x, hx, _ => ⟨x, hx, rfl, by simp⟩
  | m + 1, x, hx, hg => by
    obtain ⟨x', hx', hx'x, rfl⟩ := exists_eq_of_mul hc (n := n + m) (by rw [hx, add_assoc]) hg
      (hn.trans (Nat.le_add_right n m))
    obtain ⟨y, hy, hyx, rfl⟩ := exists_eq_of_pow_mul hc hn m hx' (hx'x ▸ hg)
    exact ⟨y, hy, hyx.trans hx'x, by rw [pow_succ', mul_assoc]⟩

/-- Let `c` be a nonsplitting class of a finite group and `g` a member of `c` lying in `H`. For
`n ≥ d · |c|`, `d` the order of `g`, prepending `[g]^m` maps the stratum `S_n(H)` onto
`S_(n+m)(H)`. -/
theorem surjOn_of_pow_mul_stratum [Finite G] (hc : c.IsNonsplitting) {H : Subgroup G}
    {g : c.carrier} (hg : (g : G) ∈ H) {n : ℕ} (hn : orderOf (g : G) * Nat.card c.carrier ≤ n)
    (m : ℕ) :
    Set.SurjOn (PresentedMonoid.of (HurwitzRel c.carrier) g ^ m * ·) (stratum H n)
      (stratum H (n + m)) := fun x ⟨hx, hxH⟩ ↦ by
  obtain ⟨y, hy, hyx, rfl⟩ := exists_eq_of_pow_mul hc hn m hx (hxH ▸ hg)
  exact ⟨y, ⟨hy, hyx.trans hxH⟩, rfl⟩

/-- **Stability of the exact-image strata.** For a nonsplitting class `c` of a finite group there
is a threshold `N`, depending only on `(G, c)`, such that for every `n ≥ N`, every subgroup `H`,
every member `g` of `c` lying in `H` and every `m`, prepending `[g]^m` is a bijection from the
stratum `S_n(H)` onto `S_(n+m)(H)`. -/
theorem exists_bijOn_of_pow_mul_stratum [Finite G] (hc : c.IsNonsplitting) :
    ∃ N, ∀ n ≥ N, ∀ (H : Subgroup G) (g : c.carrier), (g : G) ∈ H → ∀ m,
      Set.BijOn (PresentedMonoid.of (HurwitzRel c.carrier) g ^ m * ·) (stratum H n)
        (stratum H (n + m)) := by
  -- Past `N₀` the maps are onto for every member of `c`.
  set N₀ := Nat.card G * Nat.card c.carrier
  have hN₀ (g : c.carrier) {n : ℕ} (hn : N₀ ≤ n) : orderOf (g : G) * Nat.card c.carrier ≤ n :=
    (Nat.mul_le_mul_right _ orderOf_le_card).trans hn
  -- For each `H`, the cardinalities `|S_n(H)|` decrease past `N₀`, so they become constant, and
  -- surjections between finite sets of equal cardinality are bijections.
  have key (H : Subgroup G) : ∃ N, ∀ n ≥ N, ∀ g : c.carrier, (g : G) ∈ H → ∀ m,
      Set.BijOn (PresentedMonoid.of (HurwitzRel c.carrier) g ^ m * ·) (stratum H n)
        (stratum H (n + m)) := by
    by_cases hH : ∃ g : c.carrier, (g : G) ∈ H
    · obtain ⟨g₀, hg₀⟩ := hH
      have hanti : Antitone fun i ↦ (stratum H (N₀ + i) : Set (BraidOrbitMonoid c.carrier)).ncard :=
        antitone_nat_of_succ_le fun i ↦
          (Set.ncard_le_ncard (surjOn_of_pow_mul_stratum hc hg₀ (hN₀ g₀ le_self_add) 1)
            ((finite_stratum H _).image _)).trans (Set.ncard_image_le (finite_stratum H _))
      obtain ⟨j, hj⟩ := WellFoundedLT.antitone_chain_condition hanti
      refine ⟨N₀ + j, fun n hn g hg m ↦ ?_⟩
      have hsurj := surjOn_of_pow_mul_stratum hc hg (hN₀ g (le_of_add_le_left hn)) m
      have hmaps := mapsTo_of_pow_mul_stratum hg n m
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hcard : (stratum H (N₀ + j + i + m) : Set (BraidOrbitMonoid c.carrier)).ncard =
          (stratum H (N₀ + j + i) : Set (BraidOrbitMonoid c.carrier)).ncard := by
        rw [add_assoc N₀ j i, add_assoc N₀, ← hj (j + i) (Nat.le_add_right _ _),
          ← hj (j + i + m) (by omega)]
      refine ⟨hmaps, Set.injOn_of_ncard_image_eq ?_ (finite_stratum H _), hsurj⟩
      rw [hmaps.image_subset.antisymm hsurj, hcard]
    · exact ⟨0, fun n _ g hg ↦ absurd ⟨g, hg⟩ hH⟩
  -- There are finitely many subgroups, so one threshold serves them all.
  choose N hN using key
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨B, hB⟩ := (Set.finite_range N).bddAbove
  exact ⟨B, fun n hn H ↦ hN H n ((hB ⟨H, rfl⟩).trans hn)⟩

end BraidOrbitMonoid

end TauCeti
