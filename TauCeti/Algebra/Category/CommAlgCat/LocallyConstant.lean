/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Locally constant functions on prime spectra as algebras

For a commutative ring `S`, the locally constant functions `Spec A → S` form an `S`-algebra,
functorial in the commutative ring `A`: a ring map `f : A ⟶ B` acts by pulling back along
`Spec B → Spec A`. This is the algebra-valued form of the group-valued functor
`CommRingCat.locallyConstantSpec`.

* `CommRingCat.locallyConstantSpecAlgebra S`: the functor `A ↦ LC(Spec A, S)` to `S`-algebras.
* `CommRingCat.locallyConstantSpecAlgebra_obj`,
  `CommRingCat.locallyConstantSpecAlgebra_map_hom_apply`: its values, and the action of a ring map
  by pulling back.

## Provenance

Adapted from `New.Variety.oFlatLocConst` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open CategoryTheory

universe w u

namespace CommRingCat

variable (S : Type w) [CommRing S]

/-- The functor sending a commutative ring `A` to the `S`-algebra of locally constant functions
`Spec A → S`; a ring map `f : A ⟶ B` acts by pulling back along `Spec B → Spec A`. -/
-- Exposed so that importing files see its values as algebras of locally constant functions, for
-- instance to give maps out of their scalar extensions such as `PadicTest.primitiveMap`.
@[expose]
def locallyConstantSpecAlgebra : CommRingCat.{u} ⥤ CommAlgCat.{max u w} S where
  obj A := CommAlgCat.of S (LocallyConstant (PrimeSpectrum A) S)
  map f := CommAlgCat.ofHom (LocallyConstant.comapₐ S
    ⟨PrimeSpectrum.comap f.hom, PrimeSpectrum.continuous_comap _⟩)
  map_id A := CommAlgCat.hom_ext (by ext x q; simp)
  map_comp f g := CommAlgCat.hom_ext (by ext x q; simp)

/-- The value of `locallyConstantSpecAlgebra S` at `A` is the algebra of locally constant
functions `Spec A → S`. -/
lemma locallyConstantSpecAlgebra_obj (A : CommRingCat.{u}) :
    (locallyConstantSpecAlgebra S).obj A = CommAlgCat.of S (LocallyConstant (PrimeSpectrum A) S) :=
  rfl

variable {S}

/-- A ring map acts on locally constant functions on spectra by pulling back along the induced
map of spectra. -/
@[simp]
lemma locallyConstantSpecAlgebra_map_hom_apply {A B : CommRingCat.{u}} (f : A ⟶ B)
    (g : LocallyConstant (PrimeSpectrum A) S) :
    ((locallyConstantSpecAlgebra S).map f).hom g =
      g.comap ⟨PrimeSpectrum.comap f.hom, PrimeSpectrum.continuous_comap _⟩ :=
  (rfl)

end CommRingCat
