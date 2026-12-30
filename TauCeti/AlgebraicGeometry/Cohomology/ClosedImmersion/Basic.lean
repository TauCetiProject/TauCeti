/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Basic

/-!
# Cohomology and direct image along a closed immersion

For a closed immersion `f : X ⟶ Y` and a sheaf of modules `M` on `X`,
`Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)`, naturally in `M`. This allows cohomology computations
on a closed subscheme to be performed on the ambient scheme. No quasi-coherence,
Noetherianity or properness assumption is needed for this additive comparison.
It is the comparison of the underlying sheaves of abelian groups
(`AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardIso_hom_cohomologyOnTopIso_hom`).

## References

* R. Hartshorne, *Algebraic Geometry*, III, Lemma 2.10.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

open _root_.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]

/-- Direct image along a closed immersion preserves cohomology, naturally in the
coefficient sheaf of modules. -/
def cohomologyPushforwardNatIso (n : ℕ) :
    pushforward f ⋙ cohomologyFunctor Y n ≅ cohomologyFunctor X n := by
  let J := Opens.grothendieckTopology Y
  let K := Opens.grothendieckTopology X
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have htop : (Opens.map f.base).obj ⊤ = ⊤ := rfl
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (pushforward_comp_toSheaf f))
      (_root_.CategoryTheory.Sheaf.functorH J n) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F
      ((Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward AddCommGrpCat f.base)
        (_root_.CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH J n
          isTerminalTop).symm) ≪≫
      Topology.cohomologyPushforwardNatIso f.base f.isClosedEmbedding n ⊤ ≪≫
      _root_.CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH K n
        (htop ▸ isTerminalTop))

/-- The additive cohomology comparison for a sheaf of modules on a closed subscheme. -/
def cohomologyPushforwardIso (M : X.Modules) (n : ℕ) :
    AddCommGrpCat.of (Cohomology ((pushforward f).obj M) n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  (cohomologyPushforwardNatIso f n).app M

@[simp]
lemma cohomologyPushforwardNatIso_app (M : X.Modules) (n : ℕ) :
    (cohomologyPushforwardNatIso f n).app M = cohomologyPushforwardIso f M n :=
  (rfl)

@[simp]
lemma cohomologyPushforwardNatIso_hom_app (M : X.Modules) (n : ℕ) :
    (cohomologyPushforwardNatIso f n).hom.app M = (cohomologyPushforwardIso f M n).hom :=
  (rfl)

/-- On cohomology over the top open, the additive comparison is the comparison
`TauCeti.Topology.cohomologyPushforwardIso` of the underlying sheaf of abelian groups. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardIso_hom_cohomologyOnTopIso_hom
    (M : X.Modules) (n : ℕ) (x : cohomologyOn ((pushforward f).obj M) n ⊤) :
    (cohomologyPushforwardIso f M n).hom
        ((cohomologyOnTopIso ((pushforward f).obj M) n).hom x) =
      (cohomologyOnTopIso M n).hom
        ((Topology.cohomologyPushforwardIso f.base f.isClosedEmbedding
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) n ⊤).hom x) := by
  let e := cohomologyOnTopIso ((pushforward f).obj M) n
  let t := (Topology.cohomologyPushforwardNatIso f.base f.isClosedEmbedding n ⊤).hom.app
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
  -- The two descriptions of the underlying abelian sheaf of `f_* M` are equal by definition.
  have h₀ : (_root_.CategoryTheory.Sheaf.functorH _ n).map
      ((eqToHom (pushforward_comp_toSheaf f)).app M) = 𝟙 _ :=
    (congrArg _ (eqToHom_app _ _)).trans (CategoryTheory.Functor.map_id _ _)
  -- This is the definition of the comparison at `M`; the two identities come from associators.
  have h : (cohomologyPushforwardIso f M n).hom = 𝟙 _ ≫
      (_root_.CategoryTheory.Sheaf.functorH _ n).map
        ((eqToHom (pushforward_comp_toSheaf f)).app M) ≫ 𝟙 _ ≫
          (e.inv ≫ t ≫ (cohomologyOnTopIso M n).hom) := rfl
  have h' : (cohomologyPushforwardIso f M n).hom = e.inv ≫ t ≫ (cohomologyOnTopIso M n).hom := by
    rw [h, h₀]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))
  rw [h', ConcreteCategory.comp_apply]
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  exact congrArg (cohomologyOnTopIso M n).hom ((congrArg t (e.hom_inv_id_apply x)).trans
    (ConcreteCategory.congr_hom (Topology.cohomologyPushforwardNatIso_hom_app f.base
      f.isClosedEmbedding ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) n ⊤) x))

/-- The additive comparison commutes with maps of coefficient sheaves. -/
@[reassoc]
lemma cohomologyPushforwardIso_naturality {M N : X.Modules} (α : M ⟶ N) (n : ℕ) :
    (pushforward f ⋙ cohomologyFunctor Y n).map α ≫
        (cohomologyPushforwardIso f N n).hom =
      (cohomologyPushforwardIso f M n).hom ≫ (cohomologyFunctor X n).map α :=
  (cohomologyPushforwardNatIso f n).hom.naturality α

end

end TauCeti.AlgebraicGeometry
