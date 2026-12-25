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

import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.GroupTheory.Perm.Support.Disjoint
import Mathlib.Order.Filter.Germ.Basic
import TauCeti.Algebra.Group.Action.ScalarAction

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
  -- `w` is the identity along `l` exactly when it stabilizes the germ of `id` along `l`
  have hmem (w : G) : w ∈ stabilizer G ((id : X → X) : l.Germ X) ↔ ∀ᶠ x in l, w • x = x := by
    rw [mem_stabilizer_iff, ← Germ.coe_smul, Germ.coe_eq]
    rfl
  refine (hmem w).1 (Subgroup.commutator_le.2 (fun g hg h hh ↦ (hmem _).2 ?_) hw)
  have ht : Tendsto (fun x ↦ g⁻¹ • h⁻¹ • x) l l :=
    (h₁ _ (H₁.inv_mem hg)).comp (h₂ _ (H₂.inv_mem hh))
  filter_upwards [ht.eventually (hcomm g hg h hh)] with x hx
  simpa [commutatorElement_def, mul_smul] using hx

/-- If `g` and `h` preserve the set `s`, and each point of `s` is fixed by one of them, then their
commutator fixes `s` pointwise. -/
theorem commutatorElement_smul_eq_self_of_smul_eq_or_smul_eq {g h : G} {s : Set X}
    (hg : g ∈ stabilizer G s) (hh : h ∈ stabilizer G s)
    (hfix : ∀ x ∈ s, g • x = x ∨ h • x = x) {x : X} (hx : x ∈ s) : ⁅g, h⁆ • x = x := by
  -- on `s`, the elements `g` and `h` act as disjoint permutations, which commute
  let g' : stabilizer G s := ⟨g, hg⟩
  let h' : stabilizer G s := ⟨h, hh⟩
  have hdisj : (toPerm g' : Equiv.Perm s).Disjoint (toPerm h') := fun y ↦
    (hfix y y.property).imp Subtype.ext Subtype.ext
  exact congrArg Subtype.val <| commutatorElement_smul_eq_self (z := h') (g := g')
    (Equiv.ext_iff.1 hdisj.commute.symm.eq) ⟨x, hx⟩

end TauCeti
