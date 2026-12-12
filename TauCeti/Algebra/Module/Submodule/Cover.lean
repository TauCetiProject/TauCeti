/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Submodule enlargements by a simple quotient

Adjoining one vector whose class is killed by a maximal left ideal either changes nothing or adds a
simple quotient. Over a commutative ring this gives a cover test for a lattice enlarged by one
residue-field direction.
-/

public section

namespace Submodule

/-- Adjoining a vector killed modulo `L` by a maximal left ideal gives at most a cover of `L`. -/
theorem wcovBy_sup_span_singleton_of_isMaximal {R V : Type*} [Ring R]
    [AddCommMonoid V] [Module R V] (L : Submodule R V) {I : Ideal R} (hI : I.IsMaximal)
    (v : V) (hv : ∀ r ∈ I, r • v ∈ L) : L ⩿ L ⊔ R ∙ v := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  refine wcovBy_of_eq_or_eq le_sup_left fun N hLN hNL ↦ ?_
  let f := LinearMap.toSpanSingleton R V v
  have hspan : map f ⊤ = R ∙ v := (map_top f).trans (LinearMap.range_toSpanSingleton v)
  have hN : N = L ⊔ (N.comap f).map f := calc
    N = (L ⊔ R ∙ v) ⊓ N := (inf_eq_right.mpr hNL).symm
    _ = L ⊔ (N.comap f).map f := by
      rw [sup_inf_assoc_of_le _ hLN, map_comap_eq, LinearMap.range_toSpanSingleton, inf_comm]
  have hIL : I ≤ L.comap f := fun r hr ↦ by simpa [f] using hv r hr
  rcases hI.out.covBy_top.eq_or_eq (hIL.trans (comap_mono hLN)) le_top with he | he
  · exact Or.inl (hN.trans (he ▸ sup_eq_left.mpr (map_le_iff_le_comap.mpr hIL)))
  · exact Or.inr (hN.trans (he ▸ congrArg (L ⊔ ·) hspan))

end Submodule
