/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Pretorsion.Basic

/-!
# Hereditary pretorsion classes of modules over a bialgebra

Let `H` be a ring and `P` a hereditary pretorsion class of `H`-modules, that is, a class closed
under submodules, quotients and direct sums. This file transfers the general results on such classes
to classes of objects of `HopfModuleCat k H`, the category in which modules over a bialgebra `H`
over a field `k` have a tensor product over `k`. The class `P` is an abelian category with enough
injectives, and its inclusion preserves epimorphisms and monomorphisms. Except for the enough
injectives, this needs only that `P` is closed under kernels, cokernels and finite products.

## Main results

The results are in the namespace `TauCeti.HopfModuleCat`.

* `abelianFullSubcategory`: a class closed under kernels, cokernels and finite products is an
  abelian category.
* `enoughInjectives_fullSubcategory`: a hereditary pretorsion class has enough injectives.
* `preservesEpimorphisms_ι`, `preservesMonomorphisms_ι`: the inclusion of a class into the category
  of all modules preserves epimorphisms if the class is closed under cokernels, and monomorphisms if
  it is closed under kernels.
-/

public section

noncomputable section

open CategoryTheory Limits ObjectProperty

universe u v

namespace TauCeti.HopfModuleCat

variable {k : Type u}

-- The category `HopfModuleCat k H` and its abelian structure are those of `ModuleCat H` by
-- definition. In this file the general results are applied with `C := ModuleCat H`, and their
-- conclusions are used for `HopfModuleCat k H` by this equality.

section

variable {H : Type v} [Ring H] {P : ObjectProperty (HopfModuleCat k H)}

/-- A class of modules that is closed under kernels, cokernels and finite products is an abelian
category. -/
instance abelianFullSubcategory [IsClosedUnderKernels (C := ModuleCat.{u} H) P]
    [IsClosedUnderCokernels (C := ModuleCat.{u} H) P]
    [IsClosedUnderFiniteProducts (C := ModuleCat.{u} H) P] : Abelian P.FullSubcategory :=
  -- The class contains zero, the empty product.
  have : ContainsZero (C := ModuleCat.{u} H) P :=
    ⟨_, isZero_zero (ModuleCat.{u} H),
      prop_of_isTerminal (C := ModuleCat.{u} H) P _ (isZero_zero (ModuleCat.{u} H)).isTerminal⟩
  inferInstanceAs (Abelian (FullSubcategory (C := ModuleCat.{u} H) P))

/-- The inclusion of a class of modules that is closed under cokernels preserves epimorphisms: the
epimorphisms in the class are the surjective maps. -/
instance preservesEpimorphisms_ι [IsClosedUnderCokernels (C := ModuleCat.{u} H) P] :
    P.ι.PreservesEpimorphisms where
  preserves {X} _ f _ :=
    -- The class contains zero, the cokernel of the identity of `X`.
    have : ContainsZero (C := ModuleCat.{u} H) P :=
      ⟨_, isZero_cokernel_of_epi (C := ModuleCat.{u} H) (𝟙 X.obj),
        prop_cokernel (C := ModuleCat.{u} H) P (𝟙 X.obj) X.property X.property⟩
    (preservesEpimorphisms_ι_of_isNormalMonoCategory (C := ModuleCat.{u} H) P).preserves f

/-- The inclusion of a class of modules that is closed under kernels preserves monomorphisms: the
monomorphisms in the class are the injective maps. -/
instance preservesMonomorphisms_ι [IsClosedUnderKernels (C := ModuleCat.{u} H) P] :
    P.ι.PreservesMonomorphisms where
  preserves {X} _ f _ :=
    -- The class contains zero, the kernel of the identity of `X`.
    have : ContainsZero (C := ModuleCat.{u} H) P :=
      ⟨_, isZero_kernel_of_mono (C := ModuleCat.{u} H) (𝟙 X.obj),
        prop_kernel (C := ModuleCat.{u} H) P (𝟙 X.obj) X.property X.property⟩
    (preservesMonomorphisms_ι_of_isNormalEpiCategory (C := ModuleCat.{u} H) P).preserves f

end

/-- A hereditary pretorsion class of modules has enough injectives. -/
instance enoughInjectives_fullSubcategory {H : Type u} [Ring H]
    {P : ObjectProperty (HopfModuleCat k H)} [IsHereditaryPretorsionClass (A := H) P] :
    EnoughInjectives P.FullSubcategory :=
  IsHereditaryPretorsionClass.enoughInjectives.{0} (A := H) (P := P)

end TauCeti.HopfModuleCat
