/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.EtaleComparison

/-!
# The big-to-small étale comparison with abelian coefficients

For coefficients in `AddCommGrpCat.{u + 1}`, the coefficients of big fppf cohomology, the inverse
image of `π_X : (Sch/X)_ét → X_ét` exists and is fully faithful for every scheme `X`. For an
`X`-scheme `f : T ⟶ X`, the sections of `π_X⁻¹ F` over `T` are `Γ(T_ét, f⁻¹ F)`, and the inverse
image of `a_X : (Sch/X)_fppf → X_ét` is the inverse image of `π_X` followed by fppf
sheafification.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.Examples.EtaleBigComparison

variable {X T : Scheme.{u}} (f : T ⟶ X)

noncomputable example : (piXPullback X AddCommGrpCat.{u + 1}).FullyFaithful :=
  fullyFaithfulPiXPullback X _

/- **`π_X⁻¹ F (T) = Γ(T_ét, f⁻¹ F)`** for abelian étale sheaves. -/
noncomputable example (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    ((piXPullback X AddCommGrpCat.{u + 1}).obj F).obj.obj (op (Over.mk f)) ≅
      ((f.smallEtalePullback AddCommGrpCat.{u + 1}).obj F).obj.obj (op (Etale.mk (𝟙 T))) :=
  piXPullbackObjIso _ f F

/- **`a_X⁻¹ = ε⁻¹ ∘ π_X⁻¹`** for abelian étale sheaves. -/
noncomputable example :
    aXPullback X AddCommGrpCat.{u + 1} ≅
      piXPullback X AddCommGrpCat.{u + 1} ⋙ epsilonFppfEtalePullback X AddCommGrpCat.{u + 1} :=
  aXPullbackIsoComp X _

end TauCeti.Examples.EtaleBigComparison
