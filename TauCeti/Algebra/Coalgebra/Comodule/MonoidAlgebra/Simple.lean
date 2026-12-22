/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.Algebra.Coalgebra.Subcomodule.Cyclic

/-!
# Simple comodules over a monoid algebra

Let `k[G]` be the monoid algebra of a type `G` over a field `k`. The simple comodules over `k[G]`
are the lines on which the coaction is `v ↦ v ⊗ g` for some `g : G`. When `G` is a commutative
group, `k[G]` is the coordinate ring of the diagonalizable group `D(G)`, and this says that the
simple representations of `D(G)` are its characters.

## Main results

* `TauCeti.Comodule.isSimpleOrder_subcomodule_iff_finrank_eq_one`: a comodule over `k[G]` is simple
  exactly when it is a line of pure weight.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {k G L : Type*} [Field k] [AddCommGroup L] [Module k L] [Comodule k (MonoidAlgebra k G) L]

/-- **The simple comodules over a monoid algebra are the lines of pure weight.** A comodule `L` over
`k[G]` is simple exactly when it is one-dimensional with coaction `v ↦ v ⊗ g` for some `g : G`. For
a commutative group `G`, the simple representations of the diagonalizable group `D(G)` are its
characters. -/
theorem isSimpleOrder_subcomodule_iff_finrank_eq_one :
    IsSimpleOrder (Subcomodule k (MonoidAlgebra k G) L) ↔ Module.finrank k L = 1 ∧
      ∃ g : G, ∀ v : L,
        coact v = v ⊗ₜ[k] (MonoidAlgebra.single g 1 : MonoidAlgebra k G) := by
  constructor
  · intro _
    have := nontrivial_of_isSimpleOrder k (MonoidAlgebra k G) L
    -- The weight spaces span `L`, so one of them is nonzero; it is a subcomodule, hence everything.
    obtain ⟨g, hg⟩ : ∃ g, weightSpace k G L g ≠ ⊥ := by
      by_contra! h
      exact bot_ne_top ((iSup_eq_bot.mpr h).symm.trans (iSup_weightSpace_eq_top k G L))
    have htop : weightSubcomodule k G L g = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left fun h ↦ hg <| by
        rw [← weightSubcomodule_toSubmodule, h, Subcomodule.bot_toSubmodule]
    have hcoact (v : L) : coact v = v ⊗ₜ[k] (MonoidAlgebra.single g 1 : MonoidAlgebra k G) :=
      mem_weightSpace.mp (mem_weightSubcomodule.mp (htop ▸ Subcomodule.mem_top v))
    obtain ⟨v, hv₀⟩ := exists_ne (0 : L)
    refine ⟨finrank_eq_one v hv₀ fun w ↦ ?_, g, hcoact⟩
    -- The subcomodule that `v` generates is the line of `v`, and it is everything as well.
    have hw : w ∈ Subcomodule.cyclic k (MonoidAlgebra k G) v := by
      rw [Subcomodule.cyclic_eq_top_of_ne_zero hv₀]
      exact Subcomodule.mem_top w
    obtain ⟨φ, rfl⟩ := Subcomodule.mem_cyclic.mp hw
    exact ⟨φ (MonoidAlgebra.single g 1), by
      rw [coactComponent_apply, hcoact, LinearMap.tensorComponent_tmul]⟩
  · rintro ⟨h, -⟩
    have := Module.nontrivial_of_finrank_eq_succ h
    have : IsSimpleModule k L := isSimpleModule_iff_finrank_eq_one.mpr h
    have : Nontrivial (Subcomodule k (MonoidAlgebra k G) L) :=
      Subcomodule.nontrivial_iff.mpr inferInstance
    exact ⟨fun N ↦ (eq_bot_or_eq_top N.toSubmodule).imp
      Subcomodule.toSubmodule_eq_bot.mp Subcomodule.toSubmodule_eq_top.mp⟩

end TauCeti.Comodule
