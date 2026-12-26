/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ProjectiveLine.ChernClass
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Class
public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd

/-!
# Tensoring the first Chern class `η` of `𝒪(1)` with arbitrary coefficients

For a ring-valued functor `g : C ⥤ CommRingCat` with `ℕ`-divisible unit groups, the first Chern
class `TauCeti.projLineEtaClass g ∈ Ext²(ℤ[g ⋙ projLine], 𝕋_g)` of `𝒪(1)` is a degree-two class
between two flat-valued functors: its source `g ⋙ projLine ⋙ AddCommGrpCat.free` is a free abelian
functor and its target `(g ⋙ CommRingCat.additiveUnits).tateFunctor` is a Tate module, both torsion
free. By `CategoryTheory.Abelian.exists_isTensorClass` such a class extends to a family of classes
in `Ext²(S ⊗ φ^* ℤ[g ⋙ projLine], S ⊗ φ^* 𝕋_g)` for every coefficient functor `S`, flat-valued or
not. `TauCeti.projLineEtaTensorFamily g` is a choice of such a family; through the Tate action it is
the product with `η` on a coefficient that the projective line formula uses.

## Main definitions

* `TauCeti.projLineEtaTensorFamily`: a tensor-class family for `projLineEtaClass g`.

## Main results

* `TauCeti.isTensorClass_projLineEtaTensorFamily`: the family tensors `projLineEtaClass g` with
  every coefficient functor, hence is natural in it, agrees with `S ⊗ -` on flat-valued
  coefficients, and is compatible with restriction.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.TorsionCoeff.etaTensor`,
`New.Variety.TorsionCoeff.isTensorClass_etaTensor`), generalized from `TestOver A` to an arbitrary
ring-valued functor `g : C ⥤ CommRingCat` with `ℕ`-divisible unit groups and built directly on
`TauCeti.projLineEtaClass`.
-/

public section

open CategoryTheory Abelian

universe t w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] (g : C ⥤ CommRingCat.{max u v w})
  [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
  [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]

/-- A choice of tensor-class family (`CategoryTheory.Abelian.exists_isTensorClass`) for the first
Chern class `TauCeti.projLineEtaClass g` of `𝒪(1)`: for every category `D`, functor `φ : D ⥤ C` and
coefficient functor `S : D ⥤ AddCommGrpCat`, a degree-two class in
`Ext²(S ⊗ φ^* ℤ[g ⋙ projLine], S ⊗ φ^* 𝕋_g)`. -/
noncomputable def projLineEtaTensorFamily :
    TensorClassFamily (g ⋙ projLine ⋙ AddCommGrpCat.free)
      (g ⋙ CommRingCat.additiveUnits).tateFunctor :=
  (exists_isTensorClass (projLineEtaClass.{t} g)).choose

/-- `TauCeti.projLineEtaTensorFamily g` tensors the first Chern class `TauCeti.projLineEtaClass g`
with every coefficient functor, flat-valued or not. -/
theorem isTensorClass_projLineEtaTensorFamily :
    IsTensorClass (projLineEtaClass.{t} g) (projLineEtaTensorFamily.{t, w, v, u} g) :=
  (exists_isTensorClass (projLineEtaClass.{t} g)).choose_spec

end TauCeti
