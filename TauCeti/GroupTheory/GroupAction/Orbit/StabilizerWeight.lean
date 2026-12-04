/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.BigOperators.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Stabiliser weights on the orbits of a finite group

Let a finite group `G` act on a type `X` and let `c` be an element of an additive commutative
monoid `A`. A *stabiliser weight* is a function `u : X → A` whose translates add up to `c`, that
is `∑_{g ∈ G} u (g • x) = c` for every `x`. The sum `∑_g u (g • x)` is `|Stab(x)|` times the sum
of `u` over the orbit of `x` (`TauCeti.MulAction.sum_smul_eq_natCard_stabilizer_nsmul`). Hence a
stabiliser weight exists exactly when `c` is a multiple `|Stab(x)| • w` for every `x`. For the
converse, choose such a `w` on each orbit and place it at the chosen representative of the orbit.
No finiteness of `X` is needed. For `A = ℕ` the condition is that every stabiliser order
divides `c`.

Multiplication by a stabiliser weight is an operator on functions on `X` whose conjugates under
the translation action add up to `c`; see
`Representation.sum_funLeft_inv_comp_piMap_comp_funLeft`.

## Main results

* `TauCeti.MulAction.exists_sum_smul_eq_iff`: a weight `u : X → A` with `∑_g u (g • x) = c` for
  every `x` exists if and only if `c` is a multiple `|Stab(x)| • w` for every `x`.
* `TauCeti.MulAction.exists_sum_smul_eq_iff_natCard_stabilizer_dvd`: for `A = ℕ`, such a weight
  exists if and only if every stabiliser order divides `c`.

## Provenance

The construction of the weight follows `New.Patching.exists_orbit_weight` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC), the
combinatorial core of `New.Patching.BaseLevel.exists_higman_operator`, stated here for an
arbitrary action of a finite group.
-/

public section

namespace TauCeti.MulAction

open _root_.MulAction

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- If `c` is a multiple `|Stab(x)| • w` for every `x`, some `u : X → A` satisfies
`∑_g u (g • x) = c` for every `x`. -/
theorem exists_sum_smul_eq_of_forall_exists_nsmul_eq {A : Type*} [AddCommMonoid A] {c : A}
    (hc : ∀ x : X, ∃ w : A, Nat.card (stabilizer G x) • w = c) :
    ∃ u : X → A, ∀ x, ∑ g : G, u (g • x) = c := by
  classical
  choose w hw using hc
  -- `u` is `w q.out` at the chosen representative `q.out` of each orbit `q` and `0` elsewhere.
  let W : orbitRel.Quotient G X → A := fun q ↦ w q.out
  let u : X → A := fun y ↦
    if y = (Quotient.mk (orbitRel G X) y).out then W (Quotient.mk (orbitRel G X) y) else 0
  refine ⟨u, fun x ↦ (sum_smul_eq_natCard_stabilizer_nsmul u x).trans ?_⟩
  have hout : orbitRel G X (Quotient.mk (orbitRel G X) x).out x := Quotient.mk_out x
  have hsum : ∑ᶠ y ∈ orbit G x, u y = W (Quotient.mk (orbitRel G X) x) :=
    finsum_mem_ite_eq_out_eq W (fun y hy ↦ Quotient.sound (orbitRel_apply.mpr hy))
      (orbitRel_apply.mp hout)
  rw [hsum, ← TauCeti.card_stabilizer_of_orbitRel hout]
  exact hw _

/-- A weight `u : X → A` with `∑_g u (g • x) = c` for every `x` exists if and only if `c` is a
multiple `|Stab(x)| • w` for every `x`. -/
theorem exists_sum_smul_eq_iff {A : Type*} [AddCommMonoid A] {c : A} :
    (∃ u : X → A, ∀ x, ∑ g : G, u (g • x) = c) ↔
      ∀ x : X, ∃ w : A, Nat.card (stabilizer G x) • w = c :=
  ⟨fun ⟨u, hu⟩ x ↦ ⟨_, (sum_smul_eq_natCard_stabilizer_nsmul u x).symm.trans (hu x)⟩,
    exists_sum_smul_eq_of_forall_exists_nsmul_eq⟩

/-- A weight `u : X → ℕ` with `∑_g u (g • x) = c` for every `x` exists if and only if every
stabiliser order divides `c`. -/
theorem exists_sum_smul_eq_iff_natCard_stabilizer_dvd {c : ℕ} :
    (∃ u : X → ℕ, ∀ x, ∑ g : G, u (g • x) = c) ↔ ∀ x : X, Nat.card (stabilizer G x) ∣ c :=
  exists_sum_smul_eq_iff.trans <| forall_congr' fun _ ↦
    ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩⟩

end TauCeti.MulAction
