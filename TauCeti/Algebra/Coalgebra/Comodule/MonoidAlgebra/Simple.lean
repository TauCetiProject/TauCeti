/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Simple
import TauCeti.Algebra.Coalgebra.Subcomodule.Finrank

/-!
# Simple comodules over a monoid algebra

Let `k[G]` be the monoid algebra of a type `G` over a field `k`. The simple comodules over `k[G]`
are the lines on which the coaction is `v ↦ v ⊗ g` for some `g : G`. When `G` is a commutative
group, `k[G]` is the coordinate ring of the diagonalizable group `D(G)`, and this says that the
simple representations of `D(G)` are its characters.

## Main results

* `TauCeti.Comodule.exists_forall_coact_eq_tmul_single`: the coaction of a simple comodule over
  `R[G]`, for a commutative semiring `R`, is `v ↦ v ⊗ g` for some `g : G`.
* `TauCeti.Comodule.isSimpleOrder_subcomodule_iff_finrank_eq_one`: a comodule over `k[G]` is simple
  exactly when it is one-dimensional.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

/-- **A simple comodule over a monoid algebra has pure weight.** If `L` is a simple comodule over
`R[G]`, its coaction is `v ↦ v ⊗ g` for some `g : G`. Here `R` is any commutative semiring. -/
theorem exists_forall_coact_eq_tmul_single (R G L : Type*) [CommSemiring R] [AddCommMonoid L]
    [Module R L] [Comodule R (MonoidAlgebra R G) L]
    [IsSimpleOrder (Subcomodule R (MonoidAlgebra R G) L)] :
    ∃ g : G, ∀ v : L, coact v = v ⊗ₜ[R] (MonoidAlgebra.single g 1 : MonoidAlgebra R G) := by
  have := nontrivial_of_isSimpleOrder R (MonoidAlgebra R G) L
  -- The weight spaces span `L`, so one of them is nonzero; it is a subcomodule, hence everything.
  obtain ⟨g, hg⟩ : ∃ g, weightSpace R G L g ≠ ⊥ := by
    by_contra! h
    exact bot_ne_top ((iSup_eq_bot.mpr h).symm.trans (iSup_weightSpace_eq_top R G L))
  have htop : weightSubcomodule R G L g = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun h ↦ hg <| by
      rw [← weightSubcomodule_toSubmodule, h, Subcomodule.bot_toSubmodule]
  exact ⟨g, fun v ↦ mem_weightSpace.mp (mem_weightSubcomodule.mp (htop ▸ Subcomodule.mem_top v))⟩

variable {k G L : Type*} [Field k] [AddCommGroup L] [Module k L] [Comodule k (MonoidAlgebra k G) L]

/-- **The simple comodules over a monoid algebra are the one-dimensional ones.** By
`TauCeti.Comodule.exists_forall_coact_eq_tmul_single` the coaction of such a comodule is `v ↦ v ⊗ g`
for some `g : G`. For a commutative group `G`, the simple representations of the diagonalizable
group `D(G)` are its characters. -/
theorem isSimpleOrder_subcomodule_iff_finrank_eq_one :
    IsSimpleOrder (Subcomodule k (MonoidAlgebra k G) L) ↔ Module.finrank k L = 1 :=
  ⟨fun _ ↦ finrank_eq_one_of_groupLikeSetSpan_eq_top (MonoidAlgebra.groupLikeSetSpan_eq_top k G),
    Subcomodule.isSimpleOrder_of_finrank_eq_one⟩

end TauCeti.Comodule
