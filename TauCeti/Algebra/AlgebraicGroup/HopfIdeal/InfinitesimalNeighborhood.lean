/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Nakayama
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Annihilator
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Connected

/-!
# Closed subgroups containing every infinitesimal neighbourhood of the identity

Let `G = Spec H` be a connected Noetherian affine group scheme over a commutative ring `R`, with
augmentation ideal `I`. The closed subscheme `Spec (H ⧸ I ^ n)` is the infinitesimal neighbourhood
of order `n - 1` of the identity. This file proves that **a flat closed subgroup of `G` that
contains every infinitesimal neighbourhood of the identity is all of `G`**: a Hopf ideal `J` with
`H ⧸ J` flat over `R` and `J ≤ I ^ n` for all `n` is zero. Over a field, every closed subgroup is
flat, and `G` is Noetherian when it is of finite type.

Neither the group nor the subgroup need be smooth. Over a field, if the subgroup is smooth, the
first-order neighbourhood suffices: a smooth closed subgroup with the full Lie algebra is everything
(`TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top`). For a general subgroup this fails, and all
orders are needed: in characteristic `p`, the kernel of Frobenius in the additive group has the full
Lie algebra.

## Proof

By Krull's intersection theorem there is `u` in the annihilator of `J` with `ε u = 1`: the subgroup
`V(J)` agrees with `G` near the identity. Translation by the points of `V(J)` spreads this over
`V(J)`, so `J` is idempotent (`TauCeti.HopfIdeal.isIdempotentElem_toIdeal_of_mem_annihilator`).
Then `V(J)` is open and closed in the connected `G`.

## Main results

* `TauCeti.HopfIdeal.eq_bot_of_forall_toIdeal_le_pow_augmentationIdeal`: in a Noetherian
  commutative Hopf algebra with connected spectrum, a Hopf ideal with flat quotient that lies in
  every power of the augmentation ideal is zero.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

namespace TauCeti.HopfIdeal

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **A flat closed subgroup of a connected group that contains every infinitesimal neighbourhood of
the identity is the whole group.** Let `H` be a Noetherian commutative Hopf algebra over a
commutative ring `R`, with connected spectrum. A Hopf ideal `J` with `H ⧸ J` flat over `R` that lies
in every power of the augmentation ideal is zero. No smoothness is needed. -/
theorem eq_bot_of_forall_toIdeal_le_pow_augmentationIdeal [IsNoetherianRing H]
    [ConnectedSpace (PrimeSpectrum H)] {J : HopfIdeal R H} [Module.Flat R (H ⧸ J.toIdeal)]
    (hJ : ∀ n, J.toIdeal ≤ Bialgebra.AugmentationIdeal R H ^ n) : J = ⊥ := by
  have : Nontrivial H := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Nontrivial R := (algebraMap R H).domain_nontrivial
  let I := Bialgebra.AugmentationIdeal R H
  -- By Krull's intersection theorem, one element of the augmentation ideal acts as the identity
  -- on the intersection of its powers.
  obtain ⟨r, hrI, hr⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I
    (⨅ n : ℕ, I ^ n • ⊤ : Submodule H H) (IsNoetherian.noetherian _) fun x hx ↦ by
      obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp hx
      exact hr ▸ Submodule.smul_mem_smul r.property hx
  refine eq_bot_of_isIdempotentElem J (IsNoetherian.noetherian _)
    (J.isIdempotentElem_toIdeal_of_mem_annihilator (u := 1 - r) ?_ ?_)
  · refine Submodule.mem_annihilator.mpr fun x hx ↦ ?_
    rw [sub_smul, one_smul, hr x (Submodule.mem_iInf _ |>.mpr fun n ↦ by simpa using hJ n hx),
      sub_self]
  · have h : Coalgebra.counit (R := R) r = 0 := by
      simpa using RingHom.mem_ker.mp hrI
    rw [map_sub, Bialgebra.counit_one, h, sub_zero]

end TauCeti.HopfIdeal
