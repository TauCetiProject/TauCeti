/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal

/-!
# The functor `M ↦ i^* M~` on a formal spectrum is monoidal

Let `A` be an adic ring and `i : Spf A ⟶ Spec A` the canonical morphism. The functor `M ↦ i^* M~`
from `A`-modules to `𝒪`-modules on `Spf A` (`TauCeti.FormalScheme.Spf.pullbackTilde`) is the
composite of `M ↦ M~` and the inverse image along `i`. Both are braided monoidal and send free
modules to free modules, hence so does the composite.

## Main declarations

* `TauCeti.FormalScheme.Spf.pullbackTildeBraided`: `M ↦ i^* M~` is a braided monoidal functor.
* `TauCeti.FormalScheme.Spf.pullbackTildeFreeIso`: it sends the free module on `I` to the free sheaf
  of modules on `I`.
* `TauCeti.FormalScheme.Spf.preservesFiniteLimits_tensorLeft_pullbackTilde_free`: the sheaves
  associated with free modules are flat.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace TauCeti.FormalScheme.Spf

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The functor `M ↦ i^* M~` is braided monoidal, as a composite of such functors. -/
@[no_expose] instance pullbackTildeBraided : (pullbackTilde A).Braided :=
  letI := TauCeti.AlgebraicGeometry.tildeBraided (R := .of A)
  -- modules on the scheme `Spec A` and on it as a formal scheme are the same by definition
  letI : (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.Braided :=
    inferInstanceAs (𝟭 (Spec (.of A)).Modules).Braided
  letI : (Modules.pullback (ofSpfToSpec A)).Braided :=
    SheafOfModules.pullbackBraided (toRingCatSheafHom (ofSpfToSpec A))
  inferInstanceAs (tilde.functor (.of A) ⋙ (Spec (.of A)).toFormalSchemeModulesEquiv.inverse ⋙
    Modules.pullback (ofSpfToSpec A)).Braided

variable {A} in
/-- The functor `M ↦ i^* M~` sends free modules to free modules. -/
def pullbackTildeFreeIso (I : Type u) :
    (pullbackTilde A).obj ((ModuleCat.free A).obj I) ≅ SheafOfModules.free I :=
  -- `M~` is the same module on the scheme `Spec A` and on it as a formal scheme, by definition
  (Modules.pullback (ofSpfToSpec A)).mapIso (tildeFinsupp (R := .of A) I) ≪≫
    SheafOfModules.pullbackObjFreeIso _ I

/-- The sheaves associated with free modules are flat. -/
instance preservesFiniteLimits_tensorLeft_pullbackTilde_free (I : Type u) :
    PreservesFiniteLimits
      (tensorLeft ((pullbackTilde A).obj ((ModuleCat.free A).obj I))) :=
  preservesFiniteLimits_of_natIso ((curriedTensor _).mapIso (pullbackTildeFreeIso I).symm)

end TauCeti.FormalScheme.Spf
