/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Index
import Mathlib.Topology.Homeomorph.Quotient
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Connected covers of a lattice quotient are quotients by sublattices

Let `L` be a discrete additive subgroup of a simply connected, locally path-connected topological
additive commutative group `E`. This file shows that every connected covering space of the
quotient of `E` by the translations of `L` is, up to isomorphism over it, the quotient `E ⧸ Λ` by
a subgroup `Λ ≤ L`. For instance, when `L` is a full lattice in a finite-dimensional complex vector
space `E`, such as a lattice in `ℂ`, the quotient is a complex torus. A connected cover with
finitely many sheets then corresponds to a subgroup `Λ` of finite index in `L`, which is again a
full lattice, so the cover is again a complex torus. A cover with infinitely many sheets need not
be a torus: for a lattice in `ℂ` it can be `ℂ` itself or a cylinder `ℂ ⧸ ℤ γ`.

The quotient is given as a quotient covering map `q : E → B` for the translation action of `L`
(`IsAddQuotientCoveringMap q L`), so the statements apply both to the quotient group `E ⧸ L`
(`AddSubgroup.isAddQuotientCoveringMap_of_comm`) and to the orbit space
`AddAction.orbitRel.Quotient L E` (`AddSubgroup.isAddQuotientCoveringMap_quotientMk`).

**The proof.** Let `p : X → B` be a covering map with `X` preconnected. Since `E` is simply
connected and locally path connected, `q` lifts through `p` to a continuous map `ℓ : E → X`
through any chosen point of `X` (`IsCoveringMap.existsUnique_continuousMap_lifts`). For `γ ∈ L`
the translate `u ↦ ℓ (u + γ)` is another lift, so it equals `ℓ` as soon as it agrees with `ℓ` at
one point, by uniqueness of lifts (`IsAddQuotientCoveringMap.apply_add_sub_eq_of_apply_eq`).
Hence the periods of `ℓ`, its right-translation stabilizer `Λ`
(`TauCeti.addRightTranslationStabilizer`), lie in `L`, and `ℓ z = ℓ w` exactly when `w - z ∈ Λ`.
Since `ℓ` is a continuous map between two covering spaces of `B` with locally connected target, it
is itself a covering map (`IsCoveringMap.of_comp_eq`), onto the preconnected space `X`
(`IsCoveringMap.surjective`), hence a quotient map. Its fibres are the cosets of `Λ`, so it
descends to a homeomorphism `E ⧸ Λ ≃ₜ X` (`Topology.IsQuotientMap.homeomorph`).

**The number of sheets.** Over `B = E ⧸ L`, the isomorphism identifies `p` with the projection
`E ⧸ Λ → E ⧸ L` (`AddSubgroup.quotientMapOfLE`), each of whose fibres has `[L : Λ]` points,
counted with `Nat.card` (`AddSubgroup.card_fiber_quotientMapOfLE`). So a cover with `d ≠ 0`
sheets is the quotient by a subgroup of index `d` in `L`. Over any quotient `B`, a single finite
fibre of `p` already forces `Λ` to have finite index in `L`
(`IsAddQuotientCoveringMap.relIndex_ne_zero_of_finite`): the cosets of `Λ` in `L` inject into it.

## Main results

* `IsCoveringMap.exists_continuousMap_comp_eq_and_apply_eq_apply_iff`: the lift `ℓ : E → X` of
  `q`, a covering map onto `X`, with `ℓ z = ℓ w` exactly when `w - z` lies in a subgroup
  `Λ ≤ L`.
* `IsCoveringMap.exists_homeomorph_apply_mk_eq`: a homeomorphism `e : E ⧸ Λ ≃ₜ X`, for some
  `Λ ≤ L`, with `p (e z) = q z`.
* `IsCoveringMap.exists_homeomorph_comp_eq_quotientMapOfLE`: over `E ⧸ L`, `p` is isomorphic to
  `E ⧸ Λ → E ⧸ L`, and each of its fibres has `Λ.relIndex L` points.
* `IsAddQuotientCoveringMap.relIndex_ne_zero_of_finite`: if one fibre of `p` is finite, the
  periods `Λ` of the lift have finite index in `L`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.33 (the
  lifting criterion), Proposition 1.34 (uniqueness of lifts) and Theorem 1.38 (classification of
  connected covers).
-/

public section

namespace IsCoveringMap

variable {E B X : Type*} [AddCommGroup E] [TopologicalSpace E] {L : AddSubgroup E}
  [TopologicalSpace B] {q : E → B} [TopologicalSpace X] {p : X → B}

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [PreconnectedSpace X]

/-- **The lift of a lattice quotient to a connected cover.** Let `L` be a subgroup of a simply
connected, locally path-connected additive commutative group `E`, let `q : E → B` be a quotient
covering map for the translations of `L`, and let `p : X → B` be a covering map with preconnected
total space. For any `v : E` and any point `x₀` of `X` over `q v`, there are a subgroup `Λ ≤ L`
and a continuous map `ℓ : E → X` lifting `q` through `p`, with `ℓ v = x₀`, such that `ℓ z = ℓ w`
exactly when `w - z ∈ Λ`. This lift is itself a covering map, onto `X`. -/
theorem exists_continuousMap_comp_eq_and_apply_eq_apply_iff (hq : IsAddQuotientCoveringMap q L)
    (hp : IsCoveringMap p) {v : E} {x₀ : X} (hx₀ : p x₀ = q v) :
    ∃ (Λ : AddSubgroup E) (ℓ : C(E, X)), Λ ≤ L ∧ p ∘ ℓ = q ∧ ℓ v = x₀ ∧
      IsCoveringMap ℓ ∧ Function.Surjective ℓ ∧ ∀ z w, ℓ z = ℓ w ↔ w - z ∈ Λ := by
  obtain ⟨ℓ, ⟨hℓv, hℓ⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ v x₀ hx₀
  replace hℓ : p ∘ ℓ = q := hℓ
  -- The periods of `ℓ`.
  let Λ := TauCeti.addRightTranslationStabilizer (ℓ : E → X)
  have hΛ (z w : E) : ℓ z = ℓ w ↔ w - z ∈ Λ :=
    ⟨fun h ↦ TauCeti.mem_addRightTranslationStabilizer.2
      (hq.apply_add_sub_eq_of_apply_eq hp ℓ.continuous hℓ h), fun h ↦ by
      simpa using (TauCeti.mem_addRightTranslationStabilizer.1 h z).symm⟩
  -- `ℓ` is a map of covering spaces of `B`, so a covering map, hence onto.
  have : LocallyPathConnectedSpace B := hq.toIsQuotientMap.locallyPathConnectedSpace
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have hℓcov : IsCoveringMap ℓ := hq.isCoveringMap.of_comp_eq hp ℓ.continuous hℓ
  refine ⟨Λ, ℓ, fun γ hγ ↦ ?_, hℓ, hℓv, hℓcov, hℓcov.surjective, hΛ⟩
  have h0γ : ℓ 0 = ℓ γ := (hΛ 0 γ).2 (by simpa using hγ)
  simpa using hq.apply_eq_apply_iff_sub_mem.1 <|
    (congrFun hℓ 0).symm.trans ((congrArg p h0γ).trans (congrFun hℓ γ))

/-- **Connected covers of a lattice quotient.** Let `L` be a subgroup of a simply connected,
locally path-connected additive commutative group `E`, let `q : E → B` be a quotient covering map
for the translations of `L`, and let `p : X → B` be a covering map with preconnected total space.
Then there are a subgroup `Λ ≤ L` and a homeomorphism `e : E ⧸ Λ ≃ₜ X` over `B`, that is with
`p (e z) = q z` for every `z : E`. For any `v : E` and any point `x₀` of `X` over `q v`, `e` can be
chosen to send the class of `v` to `x₀`. -/
theorem exists_homeomorph_apply_mk_eq (hq : IsAddQuotientCoveringMap q L) (hp : IsCoveringMap p)
    {v : E} {x₀ : X} (hx₀ : p x₀ = q v) :
    ∃ (Λ : AddSubgroup E) (_ : Λ ≤ L) (e : E ⧸ Λ ≃ₜ X), (∀ z : E, p (e z) = q z) ∧ e v = x₀ := by
  obtain ⟨Λ, ℓ, hΛL, hℓ, hℓv, hℓcov, hℓs, hΛ⟩ :=
    hp.exists_continuousMap_comp_eq_and_apply_eq_apply_iff hq hx₀
  -- `ℓ` is a quotient map whose fibres are the cosets of `Λ`.
  let e : E ⧸ Λ ≃ₜ X :=
    (Homeomorph.Quotient.congrRight (r := QuotientAddGroup.leftRel Λ) (r' := Setoid.ker ℓ)
      fun z w ↦ by
        rw [QuotientAddGroup.leftRel_apply, ← sub_eq_neg_add]; exact (hΛ z w).symm).trans
      (hℓcov.isQuotientMap hℓs).homeomorph
  -- Both wrappers act on representatives, so `e` sends the class of `z` to `ℓ z` by definition.
  have he (z : E) : e z = ℓ z := rfl
  refine ⟨Λ, hΛL, e, fun z ↦ ?_, by rw [he, hℓv]⟩
  rw [he]
  exact congrFun hℓ z

variable [IsTopologicalAddGroup E]

/-- **Connected covers of a quotient group by a lattice.** Let `L` be a discrete subgroup of a
simply connected, locally path-connected topological additive commutative group `E`, and let
`p : X → E ⧸ L` be a covering map with preconnected total space. Then there are a subgroup
`Λ ≤ L` and a homeomorphism `e : E ⧸ Λ ≃ₜ X` with `p ∘ e` the projection `E ⧸ Λ → E ⧸ L`, sending
the class of a chosen `v : E` to a chosen point `x₀` over the class of `v`. Every fibre of `p` has
`Λ.relIndex L` points, counted with `Nat.card`: a cover with `d ≠ 0` sheets is the quotient by a
subgroup of index `d` in `L`. -/
theorem exists_homeomorph_comp_eq_quotientMapOfLE [DiscreteTopology L] {p : X → E ⧸ L}
    (hp : IsCoveringMap p) {v : E} {x₀ : X} (hx₀ : p x₀ = v) :
    ∃ (Λ : AddSubgroup E) (hΛ : Λ ≤ L) (e : E ⧸ Λ ≃ₜ X),
      p ∘ e = AddSubgroup.quotientMapOfLE hΛ ∧ e v = x₀ ∧
        ∀ y : E ⧸ L, Nat.card (p ⁻¹' {y}) = Λ.relIndex L := by
  obtain ⟨Λ, hΛ, e, hpe, hev⟩ := hp.exists_homeomorph_apply_mk_eq
    (L.isAddQuotientCoveringMap_of_comm (isDiscrete_iff_discreteTopology.2 ‹_›)) hx₀
  have hpe' : p ∘ e = AddSubgroup.quotientMapOfLE hΛ := by
    ext z
    induction z using QuotientAddGroup.induction_on
    simpa only [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk] using hpe _
  refine ⟨Λ, hΛ, e, hpe', hev, fun y ↦ ?_⟩
  rw [← AddSubgroup.card_fiber_quotientMapOfLE hΛ y, ← hpe']
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun _ ↦ by simp).symm

end IsCoveringMap

namespace IsAddQuotientCoveringMap

variable {E B X : Type*} [AddCommGroup E] [TopologicalSpace E] {L Λ : AddSubgroup E}
  [TopologicalSpace B] {q : E → B} {p : X → B}

/-- **A cover with a finite fibre has finite index.** Let `q : E → B` be a quotient covering map
for the translations of `L`, and let `ℓ : E → X` lift `q` through `p : X → B`, with `ℓ z = ℓ w`
exactly when `w - z ∈ Λ`, as for the lift of
`IsCoveringMap.exists_continuousMap_comp_eq_and_apply_eq_apply_iff`. If one fibre of `p` is
finite, then `Λ` has finite index in `L`: `γ ↦ ℓ (v + γ)` maps the cosets of `Λ` in `L`
injectively into the fibre over `q v`. -/
theorem relIndex_ne_zero_of_finite (hq : IsAddQuotientCoveringMap q L) {ℓ : E → X}
    (hℓ : p ∘ ℓ = q) (hΛ : ∀ z w, ℓ z = ℓ w ↔ w - z ∈ Λ) {v : E}
    (hfin : (p ⁻¹' {q v}).Finite) : Λ.relIndex L ≠ 0 := by
  have := hfin.to_subtype
  have hmem (γ : L) : ℓ (v + γ) ∈ p ⁻¹' {q v} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← Function.comp_apply (f := p), hℓ,
      hq.apply_eq_apply_iff_sub_mem]
    simp
  have hrel (a b : L) : ℓ (v + a) = ℓ (v + b) ↔ -a + b ∈ Λ.addSubgroupOf L := by
    rw [hΛ, AddSubgroup.mem_addSubgroupOf, add_sub_add_left_eq_sub, AddSubgroup.coe_add,
      AddSubgroup.coe_neg, neg_add_eq_sub]
  -- The cosets of `Λ` in `L` inject into the finite fibre over `q v`.
  have : Finite (L ⧸ Λ.addSubgroupOf L) := by
    refine Finite.of_injective (β := p ⁻¹' {q v})
      (Quotient.lift (fun γ : L ↦ (⟨ℓ (v + γ), hmem γ⟩ : p ⁻¹' {q v})) fun a b h ↦
        Subtype.ext ((hrel a b).2 (QuotientAddGroup.leftRel_apply.1 h))) fun a b h ↦ ?_
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact Quotient.sound (QuotientAddGroup.leftRel_apply.2 ((hrel _ _).1 (congrArg Subtype.val h)))
  exact AddSubgroup.index_ne_zero_of_finite

end IsAddQuotientCoveringMap
