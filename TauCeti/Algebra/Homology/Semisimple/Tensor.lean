/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Homology.Bifunctor.Homotopy
public import TauCeti.Algebra.Homology.ModuleCat.Tensor
public import TauCeti.Algebra.Homology.Semisimple

/-!
# Tensor products of quasi-isomorphisms over a field

Over a field every cochain complex of vector spaces is homotopy equivalent to any complex it is
quasi-isomorphic to, by `HomotopyEquiv.ofQuasiIso`. Tensor products preserve homotopy
equivalences (`HomotopyEquiv.mapBifunctor`), so they preserve quasi-isomorphisms, with no
boundedness or finite-dimensionality assumption.

## Main results

* `HomologicalComplex.quasiIso_tensorHom_of_field`: over a field, the tensor product of two
  quasi-isomorphisms of cochain complexes is a quasi-isomorphism.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace HomologicalComplex

/-- Over a field, the tensor product of two quasi-isomorphisms of cochain complexes is a
quasi-isomorphism, without boundedness or finite-dimensionality assumptions. -/
theorem quasiIso_tensorHom_of_field {k : Type u} [Field k]
    {K₁ K₂ L₁ L₂ : CochainComplex (ModuleCat.{u} k) ℤ}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) [QuasiIso f] [QuasiIso g] :
    QuasiIso (tensorHom f g) := by
  let e := HomotopyEquiv.mapBifunctor (MonoidalCategory.curriedTensor (ModuleCat.{u} k))
    (ComplexShape.up ℤ) (HomotopyEquiv.ofQuasiIso f) (HomotopyEquiv.ofQuasiIso g)
  have : QuasiIso e.hom := inferInstance
  simpa only [e, HomotopyEquiv.mapBifunctor_hom, HomotopyEquiv.ofQuasiIso_hom] using this

end HomologicalComplex
