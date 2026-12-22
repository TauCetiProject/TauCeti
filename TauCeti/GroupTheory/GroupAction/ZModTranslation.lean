/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.Algebra.Group.Action.Pow

/-!
# Group actions on `ℤ/n` containing the translation by one

Let a group `G` act on `ℤ/n` so that some `c ∈ G` acts as the translation `x ↦ x + 1`, and let
`G₀` be the stabilizer of `0`. Every difference `g b - g a` is the image of `b - a` under some
element of `G₀`, so a `G₀`-invariant set `T` of differences is respected by all of `G`: if
`x - y ∈ T` then `g x - g y ∈ T`. If `G₀` is transitive on the nonzero elements, the action is
doubly transitive. These are the reductions shared by Burnside's and Schur's theorems on
permutation groups containing a full cycle.

The proofs are adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
files `POLY/Composition/BurnsidePrime.lean` and `POLY/Composition/SchurCyclic.lean`.

## Main results

* `TauCeti.ZModAction.zpow_smul_eq_add`: if `c` acts as `x ↦ x + 1`, then `c ^ k` acts as
  `x ↦ x + k`.
* `TauCeti.ZModAction.exists_mem_stabilizer_smul_sub_eq`: every difference `g • b - g • a` is the
  image of `b - a` under the stabilizer of `0`.
* `TauCeti.ZModAction.smul_sub_smul_mem`: a `G₀`-invariant set of differences is respected by
  `G`.
* `TauCeti.ZModAction.isMultiplyPretransitive_two_of_forall`: if `G₀` moves some point to every
  nonzero point, then `G` is doubly transitive.

## References

* P. Müller, *Permutation groups of prime degree, a quick proof of Burnside's theorem*,
  Arch. Math. 85 (2005), 15–17.
-/

public section

open MulAction

namespace TauCeti.ZModAction

variable {n : ℕ} {G : Type*} [Group G] [MulAction G (ZMod n)] {c : G}

/-- If `c` acts on `ℤ/n` as the translation by `1`, then `c ^ k` acts as the translation by `k`, for
every integer `k`. -/
theorem zpow_smul_eq_add (hc : ∀ x : ZMod n, c • x = x + 1) (k : ℤ) (x : ZMod n) :
    c ^ k • x = x + k := by
  simpa only [id_eq, zsmul_one] using zpow_smul_eq_add_zsmul (c := id) hc k x

/-- If `c` acts on `ℤ/n` as the translation by `1`, then for `g ∈ G` and `a, b ∈ ℤ/n` some
element `h` of the stabilizer of `0` satisfies `h • (b - a) = g • b - g • a`. -/
theorem exists_mem_stabilizer_smul_sub_eq (hc : ∀ x : ZMod n, c • x = x + 1) (g : G)
    (a b : ZMod n) :
    ∃ h ∈ stabilizer G (0 : ZMod n), h • (b - a) = g • b - g • a := by
  refine ⟨c ^ (-((g • a).cast : ℤ)) * g * c ^ (a.cast : ℤ), ?_, ?_⟩ <;>
    simp only [mem_stabilizer_iff, mul_smul, zpow_smul_eq_add hc, Int.cast_neg,
      ZMod.intCast_zmod_cast, zero_add, sub_add_cancel, ← sub_eq_add_neg, sub_self]

/-- If `c` acts on `ℤ/n` as the translation by `1`, a set `T` of differences that is invariant
under the stabilizer of `0` is respected by all of `G`: if `x - y ∈ T`, then
`g • x - g • y ∈ T`. -/
theorem smul_sub_smul_mem (hc : ∀ x : ZMod n, c • x = x + 1) {T : Set (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) (g : G) {x y : ZMod n}
    (hxy : x - y ∈ T) : g • x - g • y ∈ T := by
  obtain ⟨h, hh, hgh⟩ := exists_mem_stabilizer_smul_sub_eq hc g y x
  exact hgh ▸ hT h hh _ hxy

/-- If `c` acts on `ℤ/n` as the translation by `1` and the stabilizer of `0` moves some `m` to
every nonzero element, then the action is doubly transitive. -/
theorem isMultiplyPretransitive_two_of_forall (hc : ∀ x : ZMod n, c • x = x + 1) {m : ZMod n}
    (hm : ∀ x, x ≠ 0 → ∃ h ∈ stabilizer G (0 : ZMod n), h • m = x) :
    IsMultiplyPretransitive G (ZMod n) 2 := by
  rw [is_two_pretransitive_iff]
  intro a b a' b' hab hab'
  obtain ⟨h₁, hh₁, e₁⟩ := hm (b - a) (sub_ne_zero.2 hab.symm)
  obtain ⟨h₂, hh₂, e₂⟩ := hm (b' - a') (sub_ne_zero.2 hab'.symm)
  have e₁' : h₁⁻¹ • (b - a) = m := by rw [inv_smul_eq_iff, e₁]
  refine ⟨c ^ (a'.cast : ℤ) * h₂ * h₁⁻¹ * c ^ (-(a.cast : ℤ)), ?_, ?_⟩
  · simp only [mul_smul, zpow_smul_eq_add hc, Int.cast_neg, ZMod.intCast_zmod_cast,
      ← sub_eq_add_neg, sub_self, mem_stabilizer_iff.1 (inv_mem hh₁), mem_stabilizer_iff.1 hh₂,
      zero_add]
  · simp only [mul_smul, zpow_smul_eq_add hc, Int.cast_neg, ZMod.intCast_zmod_cast,
      ← sub_eq_add_neg, e₁', e₂, sub_add_cancel]

end TauCeti.ZModAction
