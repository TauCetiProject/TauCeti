/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.Filter.Tendsto

/-!
# Actions of commutators

## Maps transformed by scalars

Let a group `G` act on a type `X`, and let `K` act on a type `Y` by commuting scalar actions,
`a • b • y = b • a • y`. If `g` and `h` transform a map `L : X → Y` by scalars,
`L (g • x) = z_g • L x` and `L (h • x) = z_h • L x`, then their commutator fixes it:
`L (⁅g, h⁆ • x) = L x`. Applying the two laws to `g h g⁻¹ h⁻¹ • x` gives
`z_g • z_h • L (g⁻¹ • h⁻¹ • x)`; swapping the two scalars and applying the laws backwards to
`g • g⁻¹` and `h • h⁻¹` returns `L x`. No inverse scalars are needed.

## Fixed points of commutators

A commutator fixes the points at which its two entries commute. We record this for elements of a
commutator subgroup along a filter, and for two elements with disjoint supports on an invariant set.

## Main results

* `TauCeti.apply_commutatorElement_smul_of_eq_smul`: a commutator of elements transforming a map by
  scalars fixes it.
* `TauCeti.eventually_smul_eq_of_mem_commutator`: if the elements of `H₁` and `H₂` preserve a filter
  and commute along it, then every element of `⁅H₁, H₂⁆` is the identity along the filter.
* `TauCeti.commutatorElement_smul_eq_self_of_smul_eq_or_smul_eq`: if each point of an invariant set
  is fixed by `g` or by `h`, then `⁅g, h⁆` fixes the set pointwise.

## References

`TauCeti.apply_commutatorElement_smul_of_eq_smul` is extracted from the proof of
`New.Space.Splitting.zeroTerm_omega` in `src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Filter MulAction
open scoped commutatorElement Pointwise

namespace TauCeti

variable {G X Y K : Type*} [Group G] [MulAction G X] [SMul K Y] [SMulCommClass K K Y]

/-- Let `K` act on `Y` by commuting scalar actions. If `g` and `h` transform a map `L : X → Y` by
scalars, `L (g • x) = z_g • L x` and `L (h • x) = z_h • L x`, then the commutator `⁅g, h⁆` fixes
it: `L (⁅g, h⁆ • x) = L x`. -/
theorem apply_commutatorElement_smul_of_eq_smul {L : X → Y} {g h : G} {zg zh : K}
    (hg : ∀ x, L (g • x) = zg • L x) (hh : ∀ x, L (h • x) = zh • L x) (x : X) :
    L (⁅g, h⁆ • x) = L x := by
  simp only [commutatorElement_def, mul_smul, hg, hh]
  -- `z_g • z_h • L (g⁻¹ • h⁻¹ • x)`: swap the scalars and undo `g` and `h`
  rw [smul_comm, ← hg, smul_inv_smul, ← hh, smul_inv_smul]

/-- If the elements of `H₁` and `H₂` preserve the filter `l`, and the elements of `H₁` commute with
those of `H₂` along `l`, then every element of `⁅H₁, H₂⁆` is the identity along `l`. -/
theorem eventually_smul_eq_of_mem_commutator {H₁ H₂ : Subgroup G} {l : Filter X}
    (h₁ : ∀ g ∈ H₁, Tendsto (g • ·) l l) (h₂ : ∀ h ∈ H₂, Tendsto (h • ·) l l)
    (hcomm : ∀ g ∈ H₁, ∀ h ∈ H₂, ∀ᶠ x in l, g • h • x = h • g • x) {w : G} (hw : w ∈ ⁅H₁, H₂⁆) :
    ∀ᶠ x in l, w • x = x := by
  let N : Subgroup G :=
    { carrier := {w | ∀ᶠ x in l, w • x = x}
      mul_mem' := fun {a b} ha hb ↦ by
        filter_upwards [ha, hb] with x hax hbx
        rw [mul_smul, hbx, hax]
      one_mem' := Eventually.of_forall (one_smul G)
      inv_mem' := fun {a} ha ↦ by
        filter_upwards [ha] with x hx
        rw [inv_smul_eq_iff, hx] }
  refine (Subgroup.commutator_le.2 fun g hg h hh ↦ ?_ : ⁅H₁, H₂⁆ ≤ N) hw
  have ht : Tendsto (fun x ↦ g⁻¹ • h⁻¹ • x) l l :=
    (h₁ _ (H₁.inv_mem hg)).comp (h₂ _ (H₂.inv_mem hh))
  filter_upwards [ht.eventually (hcomm g hg h hh)] with x hx
  simpa [commutatorElement_def, mul_smul] using hx

/-- If `g` and `h` preserve the set `s`, and each point of `s` is fixed by one of them, then their
commutator fixes `s` pointwise. -/
theorem commutatorElement_smul_eq_self_of_smul_eq_or_smul_eq {g h : G} {s : Set X}
    (hg : g ∈ stabilizer G s) (hh : h ∈ stabilizer G s)
    (hfix : ∀ x ∈ s, g • x = x ∨ h • x = x) {x : X} (hx : x ∈ s) : ⁅g, h⁆ • x = x := by
  have key : ∀ y ∈ s, g • h • y = h • g • y := by
    intro y hy
    rcases hfix y hy with e | e
    · rcases hfix (h • y) ((mem_stabilizer_set.1 hh y).2 hy) with e' | e'
      · rw [e', e]
      · rw [smul_left_cancel h e', e, smul_left_cancel h e']
    · rcases hfix (g • y) ((mem_stabilizer_set.1 hg y).2 hy) with e' | e'
      · rw [e, smul_left_cancel g e', e]
      · rw [e, e']
  simpa [commutatorElement_def, mul_smul] using
    key _ ((mem_stabilizer_set.1 (inv_mem hg) _).2 ((mem_stabilizer_set.1 (inv_mem hh) x).2 hx))

end TauCeti
