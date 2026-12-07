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
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization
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
one point, by uniqueness of lifts (`IsCoveringMap.eq_of_comp_eq`). Hence the periods of `ℓ`, the
`γ` with `ℓ (u + γ) = ℓ u` for all `u`, form a subgroup `Λ ≤ L`, and `ℓ z = ℓ w` exactly when
`w - z ∈ Λ`. Since `ℓ` is a continuous map between two covering spaces of `B` with locally
connected target, it is itself a covering map (`IsCoveringMap.of_comp_eq`), hence open, and onto
the preconnected space `X` (`IsCoveringMap.surjective`). So `ℓ` descends to a continuous open
bijection `E ⧸ Λ → X`, that is a homeomorphism.

**The number of sheets.** Over `B = E ⧸ L`, the isomorphism identifies `p` with the projection
`E ⧸ Λ → E ⧸ L` (`AddSubgroup.quotientMapOfLE`), each of whose fibres has `[L : Λ]` points,
counted with `Nat.card` (`AddSubgroup.card_fiber_quotientMapOfLE`). So a cover with `d ≠ 0`
sheets is the quotient by a subgroup of index `d` in `L`.

## Main results

* `IsCoveringMap.exists_continuousMap_comp_eq_and_apply_eq_apply_iff`: the lift `ℓ : E → X` of
  `q`, a covering map onto `X`, with `ℓ z = ℓ w` exactly when `w - z` lies in a subgroup
  `Λ ≤ L`.
* `IsCoveringMap.exists_homeomorph_apply_mk_eq`: a homeomorphism `e : E ⧸ Λ ≃ₜ X`, for some
  `Λ ≤ L`, with `p (e z) = q z`.
* `IsCoveringMap.exists_homeomorph_comp_eq_quotientMapOfLE`: over `E ⧸ L`, `p` is isomorphic to
  `E ⧸ Λ → E ⧸ L`, and each of its fibres has `Λ.relIndex L` points.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.33 (the
  lifting criterion), Proposition 1.34 (uniqueness of lifts) and Theorem 1.38 (classification of
  connected covers).
-/

public section

namespace IsCoveringMap

variable {E B X : Type*} [AddCommGroup E] [TopologicalSpace E] {L : AddSubgroup E}
  [TopologicalSpace B] {q : E → B} [TopologicalSpace X] {p : X → B}

/-- Two points have the same image under a quotient covering map for the translations of `L`
exactly when they differ by an element of `L`. -/
private theorem apply_eq_apply_iff_sub_mem (hq : IsAddQuotientCoveringMap q L) {z w : E} :
    q z = q w ↔ w - z ∈ L := by
  rw [hq.apply_eq_iff_mem_orbit, AddAction.mem_orbit_iff]
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun h ↦ ⟨⟨z - w, by simpa using L.neg_mem h⟩, by simp [vadd_eq_add]⟩⟩
  rw [AddSubgroup.vadd_def, vadd_eq_add] at hl
  simp [← hl]

section ContinuousAdd

variable [ContinuousAdd E]

/-- A lift `ℓ : E → X` of `q` through a covering map identifies two points exactly when it
identifies every pair of points differing by the same vector: the translate of `ℓ` by an element
of `L` is another lift, so it is `ℓ` as soon as it agrees with `ℓ` once. -/
private theorem apply_add_sub_eq_of_apply_eq [PreconnectedSpace E]
    (hq : IsAddQuotientCoveringMap q L) (hp : IsCoveringMap p) {ℓ : E → X} (hℓc : Continuous ℓ)
    (hℓ : p ∘ ℓ = q) {z w : E} (hzw : ℓ z = ℓ w) (u : E) : ℓ (u + (w - z)) = ℓ u := by
  have hL : w - z ∈ L := (apply_eq_apply_iff_sub_mem hq).1 <|
    (congrFun hℓ z).symm.trans ((congrArg p hzw).trans (congrFun hℓ w))
  refine congrFun (hp.eq_of_comp_eq (g₁ := fun u ↦ ℓ (u + (w - z)))
    (hℓc.comp (continuous_id.add continuous_const)) hℓc ?_ z (by simpa using hzw.symm)) u
  ext u
  have hℓ' (a : E) : p (ℓ a) = q a := congrFun hℓ a
  simp only [Function.comp_apply, hℓ']
  exact (apply_eq_apply_iff_sub_mem hq).2 (by simpa using L.neg_mem hL)

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [PreconnectedSpace X]

/-- **The lift of a lattice quotient to a connected cover.** Let `L` be a subgroup of a simply
connected, locally path-connected additive commutative group `E` with continuous addition, let
`q : E → B` be a quotient covering map for the translations of `L`, and let `p : X → B` be a
covering map with preconnected total space. For any `v : E` and any point `x₀` of `X` over `q v`,
there are a subgroup `Λ ≤ L` and a continuous map `ℓ : E → X` lifting `q` through `p`, with
`ℓ v = x₀`, such that `ℓ z = ℓ w` exactly when `w - z ∈ Λ`. This lift is itself a covering map,
onto `X`. -/
theorem exists_continuousMap_comp_eq_and_apply_eq_apply_iff (hq : IsAddQuotientCoveringMap q L)
    (hp : IsCoveringMap p) {v : E} {x₀ : X} (hx₀ : p x₀ = q v) :
    ∃ (Λ : AddSubgroup E) (ℓ : C(E, X)), Λ ≤ L ∧ p ∘ ℓ = q ∧ ℓ v = x₀ ∧
      IsCoveringMap ℓ ∧ Function.Surjective ℓ ∧ ∀ z w, ℓ z = ℓ w ↔ w - z ∈ Λ := by
  obtain ⟨ℓ, ⟨hℓv, hℓ⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ v x₀ hx₀
  replace hℓ : p ∘ ℓ = q := hℓ
  -- The periods of `ℓ`.
  let Λ : AddSubgroup E :=
    { carrier := {γ | ∀ u, ℓ (u + γ) = ℓ u}
      zero_mem' := by simp
      add_mem' := fun {γ δ} hγ hδ u ↦ by rw [← add_assoc]; exact (hδ _).trans (hγ u)
      neg_mem' := fun {γ} hγ u ↦ by simpa using (hγ (u + -γ)).symm }
  have hΛ (z w : E) : ℓ z = ℓ w ↔ w - z ∈ Λ :=
    ⟨fun h ↦ apply_add_sub_eq_of_apply_eq hq hp ℓ.continuous hℓ h, fun h ↦ by
      simpa using (h z).symm⟩
  -- `ℓ` is a map of covering spaces of `B`, so a covering map, hence onto.
  have : LocallyPathConnectedSpace B := hq.toIsQuotientMap.locallyPathConnectedSpace
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have hℓcov : IsCoveringMap ℓ := hq.isCoveringMap.of_comp_eq hp ℓ.continuous hℓ
  refine ⟨Λ, ℓ, fun γ hγ ↦ ?_, hℓ, hℓv, hℓcov, hℓcov.surjective, hΛ⟩
  have h0γ : ℓ 0 = ℓ γ := (hΛ 0 γ).2 (by simpa using hγ)
  simpa using (apply_eq_apply_iff_sub_mem hq).1 <|
    (congrFun hℓ 0).symm.trans ((congrArg p h0γ).trans (congrFun hℓ γ))

/-- **Connected covers of a lattice quotient.** Let `L` be a subgroup of a simply connected,
locally path-connected additive commutative group `E` with continuous addition, let `q : E → B` be
a quotient covering map for the translations of `L`, and let `p : X → B` be a covering map with
preconnected total space. Then there are a subgroup `Λ ≤ L` and a homeomorphism
`e : E ⧸ Λ ≃ₜ X` over `B`, that is with `p (e z) = q z` for every `z : E`. For any `v : E` and any
point `x₀` of `X` over `q v`, `e` can be chosen to send the class of `v` to `x₀`. -/
theorem exists_homeomorph_apply_mk_eq (hq : IsAddQuotientCoveringMap q L) (hp : IsCoveringMap p)
    {v : E} {x₀ : X} (hx₀ : p x₀ = q v) :
    ∃ (Λ : AddSubgroup E) (_ : Λ ≤ L) (e : E ⧸ Λ ≃ₜ X), (∀ z : E, p (e z) = q z) ∧ e v = x₀ := by
  obtain ⟨Λ, ℓ, hΛL, hℓ, hℓv, hℓcov, hℓs, hΛ⟩ :=
    hp.exists_continuousMap_comp_eq_and_apply_eq_apply_iff hq hx₀
  -- The induced continuous open bijection `E ⧸ Λ → X`.
  let f : E ⧸ Λ → X := Quotient.lift ℓ fun z w hzw ↦
    (hΛ z w).2 (by rw [sub_eq_neg_add]; exact QuotientAddGroup.leftRel_apply.1 hzw)
  have hfo : IsOpenMap f := fun U hU ↦ by
    rw [← QuotientAddGroup.mk_surjective.image_preimage U, ← Set.image_comp]
    exact hℓcov.isOpenMap _ (hU.preimage continuous_quotient_mk')
  have hfb : Function.Bijective f := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro ⟨z⟩ ⟨w⟩ hzw
      exact QuotientAddGroup.eq.2 (by rw [← sub_eq_neg_add]; exact (hΛ z w).1 hzw)
    · obtain ⟨z, rfl⟩ := hℓs x
      exact ⟨z, rfl⟩
  exact ⟨Λ, hΛL, (Equiv.ofBijective f hfb).toHomeomorphOfContinuousOpen
    (ℓ.continuous.quotient_lift _) hfo, congrFun hℓ, hℓv⟩

end ContinuousAdd

variable [IsTopologicalAddGroup E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [PreconnectedSpace X]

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
    ext ⟨z⟩
    exact hpe z
  refine ⟨Λ, hΛ, e, hpe', hev, fun y ↦ ?_⟩
  rw [← AddSubgroup.card_fiber_quotientMapOfLE hΛ y, ← hpe']
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun _ ↦ by simp).symm

end IsCoveringMap
