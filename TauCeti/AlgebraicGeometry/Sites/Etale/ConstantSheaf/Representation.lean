/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf.Module
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Linear

/-!
# The constant étale sheaf attached to a representation

Let `S` be a scheme and `ρ` a representation of a group `G` on a `Λ`-module `N`. The constant étale
sheaf of groups `G` on `S` acts linearly on the constant étale sheaf of `Λ`-modules `N`: in terms of
locally constant functions, `(g • s) x = ρ (g x) (s x)`.

## Main declarations

* `AlgebraicGeometry.Scheme.etaleRepresentationSheaf S ρ`: the constant étale sheaf `N` with the
  linear action of the constant sheaf of groups `G` given by a representation `ρ`.
-/

public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) {Λ : Type u} [Ring Λ] {G : Type u} [Group G] {N : Type u}
  [AddCommGroup N] [Module Λ N]

/-- A representation `ρ` of a group `G` on a `Λ`-module `N` makes the constant étale sheaf of groups
`G` act on the constant étale sheaf of `Λ`-modules `N`: a locally constant function `g : U → G` acts
on a locally constant function `s : U → N` by `(g • s) x = ρ (g x) (s x)`. The body is exposed so
that its sections are locally constant functions by definition; use
`etaleRepresentationSheaf_smul_apply` for the action. -/
@[expose, implicit_reducible]
def etaleRepresentationSheaf (ρ : Representation Λ G N) :
    Sheaf.LinearMulActionSheaf Λ (etaleLocallyConstantGrpSheaf S G) :=
  letI act (U : S.Etaleᵒᵖ) :
      DistribMulAction (LocallyConstant U.unop.left G) (LocallyConstant U.unop.left N) :=
    { smul g s :=
        ⟨fun x ↦ ρ (g x) (s x), g.isLocallyConstant.comp₂ s.isLocallyConstant fun a n ↦ ρ a n⟩
      one_smul s := LocallyConstant.ext fun x ↦ congr($(map_one ρ) (s x))
      mul_smul g h s := LocallyConstant.ext fun x ↦ congr($(map_mul ρ (g x) (h x)) (s x))
      smul_zero g := LocallyConstant.ext fun x ↦ map_zero (ρ (g x))
      smul_add g s t := LocallyConstant.ext fun x ↦ map_add (ρ (g x)) (s x) (t x) }
  have comm (U : S.Etaleᵒᵖ) :
      SMulCommClass (LocallyConstant U.unop.left G) Λ (LocallyConstant U.unop.left N) :=
    ⟨fun g r s ↦ LocallyConstant.ext fun x ↦ map_smul (ρ (g x)) r (s x)⟩
  { sheaf := etaleLocallyConstantModuleSheaf S Λ N
    distribMulAction := act
    smulCommClass := comm
    map_smul _ _ _ _ _ := rfl }

/-- The action of a locally constant function with values in `G` on one with values in a
representation `ρ` of `G` is pointwise. -/
-- `LocallyConstant` functions carry no such action themselves. The inner ascriptions present `g`
-- and `s` as sections of the bundled sheaves, where instance search finds the action given by `ρ`,
-- and the outer one presents the result as a function again, so that it can be evaluated.
@[simp]
lemma etaleRepresentationSheaf_smul_apply (ρ : Representation Λ G N) {U : S.Etaleᵒᵖ}
    (g : LocallyConstant U.unop.left G) (s : LocallyConstant U.unop.left N) (x : U.unop.left) :
    (show LocallyConstant U.unop.left N from
      (show (etaleLocallyConstantGrpSheaf S G).obj.obj U from g) •
        (show (etaleRepresentationSheaf S ρ).sheaf.obj.obj U from s)) x = ρ (g x) (s x) :=
  rfl

end AlgebraicGeometry.Scheme
