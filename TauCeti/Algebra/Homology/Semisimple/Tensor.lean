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
# Tensor products of quasi-isomorphisms over a semisimple ring

Over a commutative semisimple ring, for instance a field, every module is semisimple, so a
quasi-isomorphism of cochain complexes is a homotopy equivalence (`HomotopyEquiv.ofQuasiIso`).
Tensor products preserve homotopy equivalences (`HomotopyEquiv.mapBifunctor`), so they preserve
quasi-isomorphisms, with no boundedness or finite-dimensionality assumption.

## Main results

* `CochainComplex.quasiIso_tensorHom_of_isSemisimpleRing`: over a commutative semisimple ring,
  the tensor product of two quasi-isomorphisms of cochain complexes is a quasi-isomorphism.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace CochainComplex

/-- Over a commutative semisimple ring, for instance a field, the tensor product of two
quasi-isomorphisms of cochain complexes is a quasi-isomorphism, without boundedness or
finite-dimensionality assumptions. -/
theorem quasiIso_tensorHom_of_isSemisimpleRing {k : Type u} [CommRing k] [IsSemisimpleRing k]
    {K₁ K₂ L₁ L₂ : CochainComplex (ModuleCat.{u} k) ℤ}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) [QuasiIso f] [QuasiIso g] :
    QuasiIso (HomologicalComplex.tensorHom f g) := by
  let e := HomotopyEquiv.mapBifunctor (MonoidalCategory.curriedTensor (ModuleCat.{u} k))
    (ComplexShape.up ℤ) (HomotopyEquiv.ofQuasiIso f) (HomotopyEquiv.ofQuasiIso g)
  have : QuasiIso e.hom := inferInstance
  simpa only [e, HomotopyEquiv.mapBifunctor_hom, HomotopyEquiv.ofQuasiIso_hom] using this

end CochainComplex
