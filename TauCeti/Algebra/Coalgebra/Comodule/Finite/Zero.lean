/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic

/-!
# Zero objects among the finitely generated comodules

A finitely generated comodule over a coalgebra over a commutative semiring is a zero object of
`TauCeti.FGComoduleCat` exactly when its underlying module is trivial.

## Main result

* `TauCeti.FGComoduleCat.isZero_iff_subsingleton`: the zero objects are the trivial modules.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The zero objects among the finite comodules are those whose underlying module is trivial. -/
theorem isZero_iff_subsingleton {M : FGComoduleCat.{u, v, w} R C} : IsZero M ↔ Subsingleton M := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun m ↦ ?_, fun h ↦ ?_⟩
  · simpa using ConcreteCategory.congr_hom (h.eq_of_src (𝟙 M) 0) m
  · -- The carrier of `M` is that of the ambient comodule `M.obj`, by definition.
    have : Subsingleton M.obj := h
    exact .of_full_of_faithful_of_isZero incl M (ComoduleCat.isZero_of_subsingleton R C M.obj)

end TauCeti.FGComoduleCat
