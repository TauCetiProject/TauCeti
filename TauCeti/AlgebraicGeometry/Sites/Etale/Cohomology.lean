/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.Pullback.Basic

/-!
# Étale cohomology of sheaves of modules

Let `X` be a scheme and `Λ` a ring. The étale cohomology `Hⁿ(X, F)` of an étale sheaf of
`Λ`-modules `F` on `X` is the cohomology of its underlying abelian sheaf on the small étale site,
Mathlib's `CategoryTheory.Sheaf.H`. A morphism of schemes `f : X ⟶ Y` induces a pullback
`Hⁿ(Y, F) → Hⁿ(X, f^* F)`, the case of the small étale sites of
`CategoryTheory.Sheaf.H.pullbackModule`.

## Main declarations

* `AlgebraicGeometry.Scheme.EtaleH F n`: the étale cohomology of a sheaf of `Λ`-modules.
* `AlgebraicGeometry.Scheme.Hom.etaleHPullback`: the map `Hⁿ(Y, F) → Hⁿ(X, f^* F)` for `f : X ⟶ Y`.
-/

public section

noncomputable section

universe t t' u

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ]
  [HasExt.{t} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]

/-- The étale cohomology `Hⁿ(X, F)` of an étale sheaf of `Λ`-modules `F` on `X`: the cohomology of
the underlying abelian sheaf. -/
abbrev EtaleH (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) (n : ℕ) : Type t :=
  Sheaf.H.{t} ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj F) n

variable {Y : Scheme.{u}} [HasExt.{t'} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})] (f : X ⟶ Y)

/-- The pullback `Hⁿ(Y, F) → Hⁿ(X, f^* F)` on étale cohomology along a morphism of schemes
`f : X ⟶ Y`, where `f^* F` is the inverse image as a sheaf of `Λ`-modules. This abbreviates
`CategoryTheory.Sheaf.H.pullbackModule` for the base change functor between the small étale sites,
whose lemmas apply to it: it is natural in `F` by `CategoryTheory.Sheaf.H.pullbackModule_map`,
commutes with connecting homomorphisms by `CategoryTheory.Sheaf.H.pullbackModule_δ`, and is
described on the groups `Extⁿ(Λ, F)` for the constant sheaf `Λ` by
`CategoryTheory.Sheaf.extConstantEquivH_mapExtPrecomp`. -/
abbrev Hom.etaleHPullback (F : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) (n : ℕ) :
    EtaleH.{t'} F n →+ EtaleH.{t} ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F) n :=
  Sheaf.H.pullbackModule (smallEtaleTopology X) f.smallEtaleBaseChange F n

end AlgebraicGeometry.Scheme
