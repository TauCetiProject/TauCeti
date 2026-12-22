/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.Topology.Algebra.Group.OpenSubgroup.AutomaticContinuity

/-!
# Automatic continuity of homomorphisms on local units

Let `F` be a nonarchimedean local field of characteristic zero. Every subgroup of finite index of
`Fˣ` is open (`TauCeti.isOpen_of_natCast_index_ne_zero`), since it contains the `n`-th powers for
`n` its index, and these form an open subgroup. Hence every abstract group homomorphism from `Fˣ`
to a compact nonarchimedean group (for instance, a profinite group, or the topological
abelianization of one) is continuous (`MonoidHom.continuous_of_forall_finiteIndex_isOpen`).

In positive characteristic the statement fails: the principal units are not topologically finitely
generated, and `Fˣ` has subgroups of finite index that are not open.

## Main results

* `MonoidHom.continuous_of_isNonarchimedeanLocalField`: every group homomorphism from `Fˣ` to a
  compact nonarchimedean group is continuous.

## Provenance

This is the counterpart of `New.continuous_hom_locField_units`, with its auxiliary lemma
`New.isOpen_of_forall_pow_mem`, in `grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for completions of number fields and
abelianizations of profinite groups. It is assembled here from Tau Ceti's
`TauCeti.isOpen_of_natCast_index_ne_zero` and `MonoidHom.continuous_of_forall_finiteIndex_isOpen`.
-/

public section

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : Type*} [Group M] [TopologicalSpace M] [NonarchimedeanGroup M] [CompactSpace M]

/-- **Automatic continuity on local units.** For a nonarchimedean local field `F` of
characteristic zero and a compact nonarchimedean group `M`, every group homomorphism from `Fˣ` to
`M` is continuous. -/
theorem MonoidHom.continuous_of_isNonarchimedeanLocalField (f : Fˣ →* M) : Continuous f :=
  f.continuous_of_forall_finiteIndex_isOpen fun _ _ ↦ TauCeti.isOpen_of_natCast_index_ne_zero
    (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero)
