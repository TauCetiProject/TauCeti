/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion

/-!
# Fixed points of the root subgroup of a sum of two stable roots

Let `D` be a Chevalley datum, `A` a commutative ring, and `α`, `β` roots whose sum `γ = α + β` is
a root, while `2α + β` and `α + 2β` are not roots, so that Chevalley's commutator formula reads
`⁅x_α(u), x_β(v)⁆ = x_γ(N u v)` with `N = N_{α,β}` the structure constant
(`TauCeti.DynkinType.ChevalleyDatum.commutatorElement_rootSubgroup_of_root_eq_add`). Let `F` be an
endomorphism of the points of `D` over `A` that maps the root subgroup `X_α` into itself and
fixes an element `x_β(v)` with `v` a unit.

This file proves that, when `N` is a unit of `A`, the `F`-fixed points of `X_γ` lie in the
commutator subgroup of the `F`-fixed points of `X_α` and the `F`-fixed points of `X_β`; the proof
writes each of them as a single commutator of an `F`-fixed point of `X_α` with `x_β(v)`. For an
endomorphism `F` that stabilizes the root subgroups of `α` and `β` and fixes `x_β(1)`, such as a
graph–field endomorphism of a simply laced group at two roots fixed by the graph symmetry, this
places the `F`-fixed points of `X_γ` in the derived subgroup of the group of fixed points. No
element of the torus is used, in contrast with the commutators of a root group with the torus,
which need a ring element `s` with `s² - 1` invertible; so the statement applies over the fields
with two and three elements.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.rootSubgroupPoints_mem_fixedSubgroup_of_commutatorElement_mem`:
  if `x_β(v)` and the commutator `⁅x_α(u), x_β(v)⁆` are fixed by `F`, with `N v` not a zero
  divisor, then `x_α(u)` is fixed by `F`.
* `TauCeti.DynkinType.ChevalleyDatum.fixedSubgroup_inf_range_rootSubgroupPoints_le_commutator`:
  the `F`-fixed points of `X_γ` lie in the commutator of the `F`-fixed points of `X_α` and of
  `X_β`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 11.
* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), Chapter 13.
-/

public section

open Multiplicative
open scoped commutatorElement

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
  {F : D.points A →* D.points A} {α β γ : Fin t.numRoots}
  (hγ : (t.simplyConnectedRootDatum ht).root γ =
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
  (hα : 2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
    Set.range (t.simplyConnectedRootDatum ht).root)
  (hβ : (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β ∉
    Set.range (t.simplyConnectedRootDatum ht).root)
  (hFα : (D.rootSubgroupPoints α A).range.map F ≤ (D.rootSubgroupPoints α A).range)
include hγ hα hβ hFα

/-- **A root element is fixed when its commutator with a fixed root element is.** Let
`γ = α + β` be a root while `2α + β` and `α + 2β` are not, so that
`⁅x_α(u), x_β(v)⁆ = x_γ(N u v)` with `N = N_{α,β}` the structure constant, and let `F` be an
endomorphism mapping the root subgroup of `α` into itself. If `F` fixes `x_β(v)` and the
commutator `⁅x_α(u), x_β(v)⁆`, and `N v` is not a zero divisor, then `F` fixes `x_α(u)`. -/
theorem rootSubgroupPoints_mem_fixedSubgroup_of_commutatorElement_mem {u v : A}
    (hNv : IsLeftRegular (((t.structureConstant ht α β : ℤ) : A) * v))
    (hv : D.rootSubgroupPoints β A (ofAdd v) ∈ fixedSubgroup F)
    (huv : ⁅D.rootSubgroupPoints α A (ofAdd u), D.rootSubgroupPoints β A (ofAdd v)⁆ ∈
      fixedSubgroup F) :
    D.rootSubgroupPoints α A (ofAdd u) ∈ fixedSubgroup F := by
  obtain ⟨u', hu'⟩ := hFα (Subgroup.mem_map_of_mem F ⟨ofAdd u, rfl⟩)
  obtain ⟨u', rfl⟩ := ofAdd.surjective u'
  rw [mem_fixedSubgroup] at hv huv ⊢
  -- `F` sends the commutator `x_γ(N u v)` to `x_γ(N u' v)`, where `F (x_α(u)) = x_α(u')`.
  rw [map_commutatorElement, hv, ← hu',
    D.commutatorElement_rootSubgroup_of_root_eq_add hγ hα hβ,
    D.commutatorElement_rootSubgroup_of_root_eq_add hγ hα hβ,
    (D.rootSubgroupPoints_injective γ A).eq_iff, ofAdd.injective.eq_iff] at huv
  rw [← hu', hNv (by linear_combination huv : _ * u' = _ * u)]

/-- **The fixed points of the root subgroup of a sum of two stable roots lie in a commutator
subgroup.** Let `γ = α + β` be a root while `2α + β` and `α + 2β` are not, with structure
constant `N_{α,β}` a unit of `A`, and let `F` be an endomorphism of the points of `D` over `A`
that maps the root subgroup of `α` into itself and fixes `x_β(v)` for a unit `v`. Then the
`F`-fixed points of the root subgroup of `γ` lie in the commutator subgroup of the `F`-fixed
points of the root subgroup of `α` and the `F`-fixed points of the root subgroup of `β`. The
proof writes each of them as a single commutator of an `F`-fixed point of the root subgroup of
`α` with `x_β(v)`. -/
theorem fixedSubgroup_inf_range_rootSubgroupPoints_le_commutator
    (hN : IsUnit ((t.structureConstant ht α β : ℤ) : A)) {v : A} (hv : IsUnit v)
    (hFv : D.rootSubgroupPoints β A (ofAdd v) ∈ fixedSubgroup F) :
    fixedSubgroup F ⊓ (D.rootSubgroupPoints γ A).range ≤
      ⁅fixedSubgroup F ⊓ (D.rootSubgroupPoints α A).range,
        fixedSubgroup F ⊓ (D.rootSubgroupPoints β A).range⁆ := by
  rintro _ ⟨hfix, a, rfl⟩
  obtain ⟨a, rfl⟩ := ofAdd.surjective a
  obtain ⟨c, hc⟩ := (hN.mul hv).exists_right_inv
  -- `x_γ(a)` is the commutator of `x_α(c a)` and `x_β(v)`, where `N v c = 1`.
  have hcomm : ⁅D.rootSubgroupPoints α A (ofAdd (c * a)),
      D.rootSubgroupPoints β A (ofAdd v)⁆ = D.rootSubgroupPoints γ A (ofAdd a) := by
    rw [D.commutatorElement_rootSubgroup_of_root_eq_add hγ hα hβ]
    congr 2
    linear_combination a * hc
  rw [← hcomm] at hfix ⊢
  exact Subgroup.commutator_mem_commutator
    ⟨D.rootSubgroupPoints_mem_fixedSubgroup_of_commutatorElement_mem hγ hα hβ hFα
      (hN.mul hv).isRegular.left hFv hfix, _, rfl⟩ ⟨hFv, _, rfl⟩

end TauCeti.DynkinType.ChevalleyDatum
