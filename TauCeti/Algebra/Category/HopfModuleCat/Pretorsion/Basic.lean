/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.Exact
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Pretorsion.Basic
public import TauCeti.CategoryTheory.Monoidal.Subcategory.EpiMono

/-!
# Hereditary pretorsion classes of modules over a bialgebra

Let `H` be a ring and `P` a hereditary pretorsion class of `H`-modules, that is, a class closed
under submodules, quotients and direct sums. This file transfers the general results on such classes
to classes of objects of `HopfModuleCat k H`, the category in which modules over a bialgebra `H`
over a field `k` have a tensor product over `k`. The class `P` is an abelian category with enough
injectives, and its inclusion preserves epimorphisms and monomorphisms.

If `H` is a bialgebra and `P` contains the trivial module and is closed under tensor products, then
tensoring with a module in `P` preserves epimorphisms and monomorphisms in `P`, by the instances in
`TauCeti.CategoryTheory.Monoidal.Subcategory.EpiMono`.

## Main results

The results are in the namespace `TauCeti.HopfModuleCat`.

* `abelianFullSubcategory`: a hereditary pretorsion class is an abelian category.
* `enoughInjectives_fullSubcategory`: it has enough injectives.
* `preservesEpimorphisms_ι`, `preservesMonomorphisms_ι`: its inclusion into the category of all
  modules preserves epimorphisms and monomorphisms.
-/

public section

noncomputable section

open CategoryTheory ObjectProperty

universe u v

namespace TauCeti.HopfModuleCat

variable {k : Type u}

section

variable {H : Type v} [Ring H] {P : ObjectProperty (HopfModuleCat k H)}
  [IsHereditaryPretorsionClass (A := H) P]

/-- A hereditary pretorsion class of modules is an abelian category. -/
instance abelianFullSubcategory : Abelian P.FullSubcategory :=
  inferInstanceAs (Abelian (FullSubcategory (C := ModuleCat.{u} H) P))

/-- The inclusion of a hereditary pretorsion class preserves epimorphisms: the epimorphisms in the
class are the surjective maps. -/
instance preservesEpimorphisms_ι : P.ι.PreservesEpimorphisms :=
  preservesEpimorphisms_ι_of_isNormalMonoCategory (C := ModuleCat.{u} H) P

/-- The inclusion of a hereditary pretorsion class preserves monomorphisms: the monomorphisms in the
class are the injective maps. -/
instance preservesMonomorphisms_ι : P.ι.PreservesMonomorphisms :=
  preservesMonomorphisms_ι_of_isNormalEpiCategory (C := ModuleCat.{u} H) P

end

/-- A hereditary pretorsion class of modules has enough injectives. -/
instance enoughInjectives_fullSubcategory {H : Type u} [Ring H]
    {P : ObjectProperty (HopfModuleCat k H)} [IsHereditaryPretorsionClass (A := H) P] :
    EnoughInjectives P.FullSubcategory :=
  IsHereditaryPretorsionClass.enoughInjectives.{0} (A := H) (P := P)

end TauCeti.HopfModuleCat
