/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf

/-!
# Sheaves of modules with a linear action of a sheaf of groups

Let `G` be a sheaf of groups on a site `(C, J)` and `Λ` a ring. This file defines sheaves of
`Λ`-modules on which the sections of `G` act by `Λ`-linear automorphisms, compatibly with
restriction. They are the coefficients which a `G`-torsor `P` twists into a sheaf of `Λ`-modules
`P ×^G M`, see `TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct.Linear`.

## Main declarations

* `CategoryTheory.Sheaf.LinearMulActionSheaf Λ G`: a sheaf of `Λ`-modules with a `Λ`-linear action
  of `G`.
* `CategoryTheory.Sheaf.LinearMulActionSheaf.toMulActionSheaf`: the underlying sheaf of sets with
  its action of `G`. It needs the forgetful functor to preserve the sheaf condition, which holds for
  every `Λ` on a small site, and on every site if `Λ` is small, by
  `TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable`.
* `CategoryTheory.Sheaf.LinearMulActionSheaf.smulEnd`: multiplication by a scalar, as an equivariant
  endomorphism of the underlying sheaf of sets.
-/

public section

open CategoryTheory Opposite

universe w v u t

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A sheaf of `Λ`-modules with a `Λ`-linear left action of a sheaf of groups `G`: the sections of
`G` over each object act by `Λ`-linear automorphisms on the sections of the sheaf, compatibly with
restriction. -/
structure LinearMulActionSheaf (Λ : Type t) [Ring Λ] (G : Sheaf J GrpCat.{w}) where
  /-- The underlying sheaf of `Λ`-modules. -/
  sheaf : Sheaf J (ModuleCat.{w} Λ)
  /-- The sections of `G` act on the sections of the sheaf by additive automorphisms. -/
  [distribMulAction (U : Cᵒᵖ) : DistribMulAction (G.obj.obj U) (sheaf.obj.obj U)]
  /-- The action is `Λ`-linear. -/
  [smulCommClass (U : Cᵒᵖ) : SMulCommClass (G.obj.obj U) Λ (sheaf.obj.obj U)]
  /-- The action commutes with restriction. -/
  map_smul ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (g : G.obj.obj U) (m : sheaf.obj.obj U) :
    sheaf.obj.map f (g • m) = G.obj.map f g • sheaf.obj.map f m

attribute [instance] LinearMulActionSheaf.distribMulAction LinearMulActionSheaf.smulCommClass

namespace LinearMulActionSheaf

variable {Λ : Type t} [Ring Λ] {G : Sheaf J GrpCat.{w}}

/-- The sheaf of sets underlying a sheaf of `Λ`-modules with a linear action of `G`, with its action
of `G`.

The body is exposed because its sections are, by definition, those of the sheaf of modules, with the
same action. -/
@[expose, implicit_reducible]
def toMulActionSheaf [J.HasSheafCompose (forget (ModuleCat.{w} Λ))] (M : LinearMulActionSheaf Λ G) :
    MulActionSheaf G where
  sheaf := (sheafCompose J (forget (ModuleCat.{w} Λ))).obj M.sheaf
  mulAction U := (M.distribMulAction U).toMulAction
  map_smul _ _ f g m := M.map_smul f g m

/-- The sheaf of sets underlying `M.toMulActionSheaf` is the one underlying the sheaf of modules. -/
@[simp]
lemma toMulActionSheaf_sheaf [J.HasSheafCompose (forget (ModuleCat.{w} Λ))]
    (M : LinearMulActionSheaf Λ G) :
    M.toMulActionSheaf.sheaf = (sheafCompose J (forget (ModuleCat.{w} Λ))).obj M.sheaf :=
  rfl

/-- Multiplication by a scalar `r : Λ` on a sheaf of `Λ`-modules `M` with a linear action of `G`, as
an endomorphism of the underlying sheaf of sets with an action of `G`. It is equivariant because the
action of `G` is `Λ`-linear. -/
def smulEnd [J.HasSheafCompose (forget (ModuleCat.{w} Λ))] (M : LinearMulActionSheaf Λ G) (r : Λ) :
    M.toMulActionSheaf ⟶ M.toMulActionSheaf where
  hom := ObjectProperty.homMk
    { app U := ↾fun m : M.sheaf.obj.obj U ↦ r • m
      naturality U V f := by
        ext m
        exact ((M.sheaf.obj.map f).hom.map_smul r m).symm }
  -- The sections of `M.toMulActionSheaf` are by definition those of `M`. The ascription presents
  -- `m` as a section of the sheaf of modules, where instance search finds the action of `Λ`.
  map_smul U g m := (smul_comm g r (show M.sheaf.obj.obj U from m)).symm

/-- `M.smulEnd r` sends a section `m` of `M` to `r • m`. -/
-- Apply before `simp` unfolds the sections of `M.toMulActionSheaf`.
@[simp↓]
lemma smulEnd_hom_hom_app_apply [J.HasSheafCompose (forget (ModuleCat.{w} Λ))]
    (M : LinearMulActionSheaf Λ G) (r : Λ) {U : Cᵒᵖ} (m : M.sheaf.obj.obj U) :
    (M.smulEnd r).hom.hom.app U m = r • m :=
  (rfl)

end LinearMulActionSheaf

end CategoryTheory.Sheaf
