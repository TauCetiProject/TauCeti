/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.RingTheory.Artinian.LinearMap
import TauCeti.RingTheory.Noetherian.LinearMap

/-!
# Linear maps into a module of finite length

Let `A` be a semiring and `R` a ring acting on an `A`-module `M` through `A`-linear maps. If `P` is
finitely generated over `A` and `M` has finite length over `R`, the `R`-module `Hom_A(P, M)` has
finite length (`TauCeti.isFiniteLength_linearMap`), combining
`TauCeti.isNoetherian_linearMap_of_finite` and `TauCeti.isArtinian_linearMap_of_finite`.
For `P = M` nonzero, its endomorphism module has positive finite length.
-/

public section

namespace TauCeti

/-- **Linear maps into a module of finite length.** Let `A` be a semiring and `R` a ring acting on
an `A`-module `M` through `A`-linear maps. If `P` is finitely generated over `A` and `M` has finite
length over `R`, then the `R`-module of `A`-linear maps `P → M` has finite length. -/
theorem isFiniteLength_linearMap {R A : Type*} [Ring R] [Semiring A] (P M : Type*)
    [AddCommMonoid P] [Module A P] [Module.Finite A P] [AddCommGroup M] [Module A M] [Module R M]
    [SMulCommClass A R M] (hM : IsFiniteLength R M) : IsFiniteLength R (P →ₗ[A] M) := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hM
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_linearMap_of_finite P⟩

/-- A nonzero finitely generated `A`-module of finite length over the commuting
coefficient ring `R` has positive finite endomorphism weight over `R`. -/
theorem length_end_toNat_pos (R A S : Type*) [Ring R] [Semiring A]
    [AddCommGroup S] [Module R S] [Module A S] [SMulCommClass A R S]
    [Module.Finite A S] [Nontrivial S] (hS : IsFiniteLength R S) :
    0 < (Module.length R (Module.End A S)).toNat :=
  ENat.toNat_pos Module.length_pos.ne' (Module.length_ne_top_iff.mpr
    (isFiniteLength_linearMap S S hS))

end TauCeti
