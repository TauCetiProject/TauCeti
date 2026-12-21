/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Dual

/-!
# Automatic continuity of homomorphisms on local units

Let `F` be a nonarchimedean local field of characteristic zero. Every subgroup of finite index of
`Fˣ` is open (`TauCeti.isOpen_of_natCast_index_ne_zero`), since it contains the `n`-th powers for
`n` its index, and these form an open subgroup. Hence every abstract group homomorphism from `Fˣ`
to the topological abelianization of a compact nonarchimedean (that is, profinite) group `Γ` is
continuous (`MonoidHom.continuous_topologicalAbelianization_of_forall_finiteIndex_isOpen`).

In positive characteristic the statement fails: the principal units are not topologically finitely
generated, and `Fˣ` has subgroups of finite index that are not open.

## Main results

* `TauCeti.continuous_monoidHom_topologicalAbelianization`: every group homomorphism from `Fˣ` to
  the topological abelianization of a compact nonarchimedean group is continuous.

## Provenance

This is the counterpart of `New.continuous_hom_locField_units`, with its auxiliary lemma
`New.isOpen_of_forall_pow_mem`, in `grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for completions of number fields. It is
assembled here from Tau Ceti's `TauCeti.isOpen_of_natCast_index_ne_zero` and
`MonoidHom.continuous_topologicalAbelianization_of_forall_finiteIndex_isOpen`.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [NonarchimedeanGroup Γ] [CompactSpace Γ]

/-- **Automatic continuity on local units.** For a nonarchimedean local field `F` of
characteristic zero and a compact nonarchimedean group `Γ`, every group homomorphism from `Fˣ` to
the topological abelianization of `Γ` is continuous. -/
theorem continuous_monoidHom_topologicalAbelianization
    (f : Fˣ →* TopologicalAbelianization Γ) : Continuous f :=
  f.continuous_topologicalAbelianization_of_forall_finiteIndex_isOpen fun _ _ ↦
    isOpen_of_natCast_index_ne_zero (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero)

end TauCeti
