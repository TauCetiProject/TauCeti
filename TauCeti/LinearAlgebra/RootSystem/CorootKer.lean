/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Base.Basic
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Sets of weights and the weights killed by every coroot

Let `P` be a root pairing and let `P.corootKer` be the set of weights killed by every coroot
(`RootPairing.corootKer`), which vanishes when `P` is a root system. This file treats sets `S` of
weights modulo `P.corootKer`. If membership in `S` depends only on the values of the coroots, then
`S` is a union of cosets of `P.corootKer`. If the simple coroots of a base take natural number
values below fixed bounds on `S`, then `S` has a finite image in the quotient by `P.corootKer`.

Over a domain the module `P.corootKer` is reflexive if the weights are finitely
generated, so it is in perfect duality with its dual. For a root datum these are the character and
cocharacter lattices of a torus.

## Main results

* `RootPairing.isReflexive_corootKer`: over a domain, `P.corootKer` is reflexive if the weights are
  finitely generated.
* `RootPairing.add_corootKer_eq_of_forall_mem_iff`: `S + P.corootKer = S` when membership in `S`
  depends only on the values of the coroots.
* `RootPairing.Base.finite_image_mkQ_corootKer`: the image of `S` modulo `P.corootKer` is finite
  when the simple coroots take bounded natural values on `S`.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

/-- Over a domain, the weights killed by every coroot form a reflexive module if the weights are
finitely generated. -/
instance isReflexive_corootKer [IsDomain R] [Module.Finite R M] :
    Module.IsReflexive R P.corootKer := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have h : P.corootKer = (Submodule.span R (Set.range P.coroot')).dualCoannihilator :=
    SetLike.coe_injective <| by
      ext x
      simp [mem_corootKer, Submodule.coe_dualCoannihilator_span]
  exact h ▸ Submodule.isReflexive_dualCoannihilator _

/-- If membership in `S` depends only on the values of the coroots, then adding a weight killed by
every coroot does not change it. -/
theorem add_mem_iff_of_mem_corootKer {S : Set M}
    (hS : ∀ x y : M, (∀ j, P.coroot' j x = P.coroot' j y) → (x ∈ S ↔ y ∈ S)) {x z : M}
    (hz : z ∈ P.corootKer) : x + z ∈ S ↔ x ∈ S :=
  hS _ _ fun j ↦ by rw [map_add, mem_corootKer.mp hz j, add_zero]

open Pointwise in
/-- **A set of weights cut out by conditions on the coroots is a union of cosets of the weights
killed by every coroot.** -/
theorem add_corootKer_eq_of_forall_mem_iff {S : Set M}
    (hS : ∀ x y : M, (∀ j, P.coroot' j x = P.coroot' j y) → (x ∈ S ↔ y ∈ S)) :
    S + (P.corootKer : Set M) = S := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, 0, zero_mem _, add_zero x⟩⟩
  rintro ⟨y, hy, z, hz, rfl⟩
  exact (add_mem_iff_of_mem_corootKer hS hz).mpr hy

/-- **Weights with bounded natural values on the simple coroots are finite in number modulo the
weights killed by every coroot**: a weight is determined modulo `P.corootKer` by the values of the
simple coroots. -/
theorem Base.finite_image_mkQ_corootKer (b : P.Base) {S : Set M} (c : ι → ℕ)
    (hS : ∀ x ∈ S, ∀ i ∈ b.support, ∃ n < c i, P.coroot' i x = n) :
    (P.corootKer.mkQ '' S).Finite := by
  -- `L` records the values of the simple coroots; its kernel is `P.corootKer`.
  let L : M →ₗ[R] b.support → R := LinearMap.pi fun i ↦ P.coroot' i
  have hL : P.corootKer = LinearMap.ker L := by
    simpa only [L, LinearMap.ker_pi, iInf_subtype] using
      b.iInf_ker_coroot'_support_eq_corootKer.symm
  refine Set.Finite.of_finite_image (f := P.corootKer.liftQ L hL.le) ?_
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hL.ge)).injOn
  refine (Set.Finite.pi' fun i : b.support ↦
    (Set.finite_Iio (c i)).image ((↑) : ℕ → R)).subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
  obtain ⟨n, hn, h⟩ := hS x hx i i.property
  exact ⟨n, hn, by simp [L, h]⟩

end RootPairing
