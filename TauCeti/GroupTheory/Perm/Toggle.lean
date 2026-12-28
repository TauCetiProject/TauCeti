/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.GroupTheory.Perm.FiberSubgroup
import Mathlib.Combinatorics.Hall.Basic

/-!
# Toggles, and halving a permutation of `Y × 𝔽₂`

For a function `z : Y → ZMod 2` the *toggle* `TauCeti.toggle z` is the permutation
`(y, b) ↦ (y, b + z y)` of `Y × ZMod 2`: it exchanges the two points over `y` when `z y = 1` and
fixes them when `z y = 0`. The toggles form an elementary abelian `2`-group, isomorphic to the
additive group `Y → ZMod 2`, and they are exactly the permutations of `Y × ZMod 2` that keep the
first coordinate (`TauCeti.range_toggleHom`).

When `Y` is finite, every permutation `p` of `Y × ZMod 2` can be *halved*: there are toggles
before and after `p` such that the product keeps the second coordinate
(`Equiv.Perm.exists_toggle_mul_mul_toggle_mem_fiberSubgroup`), so that
`p = toggle r * c * toggle l`, where `c` acts on the two copies `Y × {0}` and `Y × {1}` of `Y`
separately (`Equiv.Perm.exists_eq_toggle_mul_prodCongrLeft_mul_toggle`). When `p` fixes a point over
`y₀`, both toggles can be chosen to fix the two points over `y₀`
(`TauCeti.exists_toggle_mul_mul_toggle_mem_fiberSubgroup_of_apply_eq`). This is the recursive step
in the construction of rearrangeable switching networks. The proof chooses a perfect matching, by
Hall's theorem, in the `2`-regular bipartite multigraph with an edge from `y` to the first
coordinate of `p (y, b)` for every `(y, b)`; the two colours of that multigraph in Pippenger's
Theorem 2.1 are this matching and its complement.

## Main definitions

* `TauCeti.toggle`: the toggle of `Y × ZMod 2` given by a function `Y → ZMod 2`.
* `TauCeti.toggleHom`: toggles as a homomorphism from the additive group `Y → ZMod 2`.

## References

* N. Pippenger, *Rearrangeable Circuit-Switching Networks*, Technical Report 92-14, Department of
  Computer Science, University of British Columbia, 1992, Theorem 2.1.
-/

public section

open Equiv

namespace TauCeti

variable {Y : Type*}

/-- The toggle of `Y × ZMod 2` given by `z : Y → ZMod 2`: the permutation
`(y, b) ↦ (y, b + z y)`. -/
def toggle (z : Y → ZMod 2) : Perm (Y × ZMod 2) :=
  Equiv.prodCongrRight fun y => Equiv.addRight (z y)

@[simp]
theorem toggle_apply (z : Y → ZMod 2) (q : Y × ZMod 2) : toggle z q = (q.1, q.2 + z q.1) :=
  (rfl)

@[simp]
theorem toggle_zero : toggle (0 : Y → ZMod 2) = 1 := by
  ext q <;> simp

theorem toggle_add (z w : Y → ZMod 2) : toggle (z + w) = toggle z * toggle w := by
  ext q <;> simp [add_comm, add_left_comm]

/-- A toggle is an involution. -/
@[simp]
theorem toggle_mul_self (z : Y → ZMod 2) : toggle z * toggle z = 1 := by
  ext q <;> simp [add_assoc, CharTwo.add_self_eq_zero]

@[simp]
theorem toggle_inv (z : Y → ZMod 2) : (toggle z)⁻¹ = toggle z :=
  inv_eq_of_mul_eq_one_right (toggle_mul_self z)

theorem toggle_injective : Function.Injective (toggle : (Y → ZMod 2) → Perm (Y × ZMod 2)) :=
  fun z w h => funext fun y => by simpa using congr($h (y, 0))

/-- The toggles, as a homomorphism from the additive group `Y → ZMod 2` to the permutations of
`Y × ZMod 2`. -/
def toggleHom (Y : Type*) : Multiplicative (Y → ZMod 2) →* Perm (Y × ZMod 2) where
  toFun z := toggle z.toAdd
  map_one' := toggle_zero
  map_mul' z w := toggle_add z.toAdd w.toAdd

@[simp]
theorem toggleHom_apply (z : Multiplicative (Y → ZMod 2)) : toggleHom Y z = toggle z.toAdd :=
  (rfl)

theorem toggleHom_injective : Function.Injective (toggleHom Y) :=
  toggle_injective.comp Multiplicative.toAdd.injective

/-- The toggles are exactly the permutations of `Y × ZMod 2` that keep the first coordinate. -/
theorem range_toggleHom : (toggleHom Y).range = fiberSubgroup Prod.fst := by
  ext σ
  refine ⟨?_, fun hσ => ?_⟩
  · rintro ⟨z, rfl⟩
    simp [mem_fiberSubgroup]
  · obtain ⟨τ, rfl⟩ := σ.exists_prodCongrRight_eq (mem_fiberSubgroup.mp hσ)
    -- The only permutations of `ZMod 2` are its two translations.
    have key : ∀ (ρ : Perm (ZMod 2)) (b : ZMod 2), b + ρ 0 = ρ b := by decide
    exact ⟨.ofAdd fun y => τ y 0, Equiv.ext fun ⟨y, b⟩ => by simp [key]⟩

section Halving

/-- Changing both toggles of a halving by the exchange of the two copies of `Y` gives a halving. -/
theorem toggle_add_one_mul_mul_toggle_add_one_mem_fiberSubgroup {p : Perm (Y × ZMod 2)}
    {l r : Y → ZMod 2} (h : toggle r * p * toggle l ∈ fiberSubgroup Prod.snd) :
    toggle (r + 1) * p * toggle (l + 1) ∈ fiberSubgroup Prod.snd := by
  -- The new product is the old one conjugated by `toggle 1`, which exchanges the two copies of `Y`.
  have hconj : toggle (r + 1) * p * toggle (l + 1) =
      toggle 1 * (toggle r * p * toggle l) * (toggle 1)⁻¹ := by
    rw [add_comm r, toggle_add, toggle_add, toggle_inv]
    simp only [mul_assoc]
  have hnorm := (mem_normalizer_fiberSubgroup_iff (f := Prod.snd)
    (σ := toggle (1 : Y → ZMod 2))).mpr fun a b => by simp
  rw [hconj]
  exact (Subgroup.mem_normalizer_iff.mp hnorm _).mp h

/-- If `p` fixes a point over `y₀`, the two toggles of a halving of `p` agree at `y₀`. -/
theorem eq_of_toggle_mul_mul_toggle_mem_fiberSubgroup {p : Perm (Y × ZMod 2)} {l r : Y → ZMod 2}
    (h : toggle r * p * toggle l ∈ fiberSubgroup Prod.snd) {q₀ : Y × ZMod 2} (hp : p q₀ = q₀) :
    l q₀.1 = r q₀.1 := by
  have := mem_fiberSubgroup.mp h (q₀.1, q₀.2 + l q₀.1)
  simp only [Perm.mul_apply, toggle_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero,
    Prod.mk.eta, hp] at this
  exact (add_left_cancel this).symm

variable [Finite Y]

/-- Hall's condition for halving: there is a permutation `g` of `Y` such that `g y` is the first
coordinate of one of `p (y, 0)` and `p (y, 1)`, for every `y`. -/
private theorem exists_perm_fst_apply_eq (p : Perm (Y × ZMod 2)) :
    ∃ (g : Perm Y) (l : Y → ZMod 2), ∀ y, (p (y, l y)).1 = g y := by
  classical
  cases nonempty_fintype Y
  let t (y : Y) : Finset Y := Finset.univ.image fun b : ZMod 2 => (p (y, b)).1
  have hall (s : Finset Y) : s.card ≤ (s.biUnion t).card := by
    have hle : (s ×ˢ (Finset.univ : Finset (ZMod 2))).card ≤
        (s.biUnion t ×ˢ (Finset.univ : Finset (ZMod 2))).card := by
      refine Finset.card_le_card_of_injOn p (fun q hq => ?_) p.injective.injOn
      have hq : q.1 ∈ s := by simpa using hq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true,
        Finset.mem_biUnion]
      exact ⟨q.1, hq, Finset.mem_image_of_mem (fun b => (p (q.1, b)).1) (Finset.mem_univ q.2)⟩
    simpa [Finset.card_product, ZMod.card] using hle
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  choose l _ hl using fun y => Finset.mem_image.mp (hgt y)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), l, hl⟩

/-- **Halving a permutation.** For `Y` finite and every permutation `p` of `Y × ZMod 2` there are
toggles before and after `p` such that the product keeps the second coordinate. -/
theorem _root_.Equiv.Perm.exists_toggle_mul_mul_toggle_mem_fiberSubgroup (p : Perm (Y × ZMod 2)) :
    ∃ l r : Y → ZMod 2, toggle r * p * toggle l ∈ fiberSubgroup Prod.snd := by
  obtain ⟨g, l, hg⟩ := exists_perm_fst_apply_eq p
  let r (y : Y) : ZMod 2 := (p (g.symm y, l (g.symm y))).2
  -- The product carries `(y, 0)` to `(g y, 0)`, so it permutes the points `(y, 0)`.
  have h0 (y : Y) : (toggle r * p * toggle l) (y, 0) = (g y, 0) := by
    simp [r, hg, CharTwo.add_self_eq_zero]
  refine ⟨l, r, mem_fiberSubgroup.mpr fun ⟨y, b⟩ => ?_⟩
  have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  · rw [h0]
  · refine key _ fun h => ?_
    have h1 : (toggle r * p * toggle l) (y, 1) =
        (toggle r * p * toggle l) (g.symm ((toggle r * p * toggle l) (y, 1)).1, 0) := by
      rw [h0, Equiv.apply_symm_apply]
      exact Prod.ext rfl h
    simpa using congrArg Prod.snd ((toggle r * p * toggle l).injective h1)

/-- Halving a permutation `p` of `Y × ZMod 2` that fixes a point over `y₀`: the two toggles can be
chosen to fix both points over `y₀`. -/
theorem exists_toggle_mul_mul_toggle_mem_fiberSubgroup_of_apply_eq {p : Perm (Y × ZMod 2)}
    {q₀ : Y × ZMod 2} (hp : p q₀ = q₀) :
    ∃ l r : Y → ZMod 2, l q₀.1 = 0 ∧ r q₀.1 = 0 ∧
      toggle r * p * toggle l ∈ fiberSubgroup Prod.snd := by
  obtain ⟨l, r, h⟩ := p.exists_toggle_mul_mul_toggle_mem_fiberSubgroup
  have hlr := eq_of_toggle_mul_mul_toggle_mem_fiberSubgroup h hp
  obtain h0 | h1 : l q₀.1 = 0 ∨ l q₀.1 = 1 := by generalize l q₀.1 = a; revert a; decide
  · exact ⟨l, r, h0, hlr ▸ h0, h⟩
  · refine ⟨l + 1, r + 1, ?_, ?_, toggle_add_one_mul_mul_toggle_add_one_mem_fiberSubgroup h⟩ <;>
      simp [← hlr, h1, CharTwo.add_self_eq_zero]

/-- For `Y` finite, every permutation of `Y × ZMod 2` is a toggle, followed by a permutation of
each of the two copies of `Y`, followed by a toggle. -/
theorem _root_.Equiv.Perm.exists_eq_toggle_mul_prodCongrLeft_mul_toggle (p : Perm (Y × ZMod 2)) :
    ∃ (l r : Y → ZMod 2) (c : ZMod 2 → Perm Y),
      p = toggle r * Equiv.prodCongrLeft c * toggle l := by
  obtain ⟨l, r, h⟩ := p.exists_toggle_mul_mul_toggle_mem_fiberSubgroup
  obtain ⟨c, hc⟩ := (toggle r * p * toggle l).exists_prodCongrLeft_eq (mem_fiberSubgroup.mp h)
  refine ⟨l, r, c, ?_⟩
  rw [hc, mul_assoc, mul_assoc, toggle_mul_self, mul_one, ← mul_assoc, toggle_mul_self, one_mul]

end Halving

end TauCeti
