/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Representable.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# Group laws of universal rigidified line bundles

For a represented presheaf of commutative groups mapping to the rigidified Picard functor,
any rigidified line bundle representing the universal class satisfies the group laws.
Its pullbacks along test morphisms give actual rigidified isomorphisms: the neutral
parameter gives the trivial bundle, multiplication gives tensor product and inversion
gives duality.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti.AlgebraicGeometry

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {X S : Scheme.{u}} {f : X ⟶ S} {x₀ : S ⟶ X} {hx₀ : x₀ ≫ f = 𝟙 S}
  {F : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1}} {P : Over S}
  (hP : (F ⋙ forget CommGrpCat).RepresentableBy P)
  (incl : F ⟶ rigidifiedPicardFunctor f x₀ hx₀)

private def classHom (T : Over S) :
    letI := GrpObj.ofRepresentableBy P (F ⋙ forget₂ CommGrpCat GrpCat) hP
    (T ⟶ P) →* RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T) := by
  letI := GrpObj.ofRepresentableBy P (F ⋙ forget₂ CommGrpCat GrpCat) hP
  exact (incl.app (op T)).hom.comp
    (hP.homMulEquiv (F := F ⋙ forget₂ CommGrpCat GrpCat) T).toMonoidHom

private theorem classHom_apply {T : Over S} (a : T ⟶ P) :
    classHom hP incl T a = (Functor.whiskerRight incl (forget CommGrpCat)).app (op T)
      (hP.homEquiv a) := by
  -- Whiskering with `forget` applies the underlying function of `incl.app (op T)`.
  -- The composite forgetful functor agrees definitionally with `forget CommGrpCat`,
  -- so `homEquiv'` in the evaluation law reduces to `homEquiv` here.
  refine (congrArg (incl.app (op T)).hom
    (homMulEquiv_apply (F := F ⋙ forget₂ CommGrpCat GrpCat) hP a)).trans ?_
  rfl

variable (L : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ P))
  (hL : RigidifiedLineBundleClass.mk L = (incl.app (op P)) (hP.homEquiv (𝟙 P)))

include hL

private theorem mk_pullback_eq_classHom {T : Over S} (a : T ⟶ P) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ a) L) = classHom hP incl T a := by
  let inclSet := Functor.whiskerRight incl (forget CommGrpCat)
  have hLSet : RigidifiedLineBundleClass.mk L = inclSet.app (op P) (hP.homEquiv (𝟙 P)) := by
    -- The component of `inclSet` is the underlying function of `incl.app (op P)`.
    exact hL
  have h : RigidifiedLineBundleClass.mk L =
      RigidifiedLineBundleClass.mk (hP.universalRigidifiedLineBundle inclSet) :=
    hLSet.trans (hP.mk_universalRigidifiedLineBundle inclSet).symm
  rw [← RigidifiedLineBundleClass.pullback_mk]
  exact (congrArg (RigidifiedLineBundleClass.pullback
    (baseChangeSection_comp_baseChangeMap f x₀ hx₀ a)) h).trans
    ((hP.pullback_mk_universalRigidifiedLineBundle inclSet a).trans (classHom_apply hP incl a).symm)

/-- The universal rigidified family is trivial at the neutral parameter, with its canonical
rigidification. -/
theorem nonempty_rigidifiedIso_pullback_one_of_mk_eq (T : Over S) :
    letI := GrpObj.ofRepresentableBy P (F ⋙ forget₂ CommGrpCat GrpCat) hP
    Nonempty (RigidifiedIso
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ (1 : T ⟶ P)) L)
      (RigidifiedLineBundle.trivial (baseChangeSection f x₀ hx₀ T))) := by
  let := GrpObj.ofRepresentableBy P (F ⋙ forget₂ CommGrpCat GrpCat) hP
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [mk_pullback_eq_classHom hP incl L hL, ← RigidifiedLineBundleClass.one_def, map_one]

/-- The family at the product of two parameters is the tensor product of their families,
with the tensor product of their trivializations. -/
theorem nonempty_rigidifiedIso_pullback_mul_of_mk_eq {T : Over S} :
    letI := GrpObj.ofRepresentableBy P (F ⋙ forget₂ CommGrpCat GrpCat) hP
    ∀ a b : T ⟶ P, Nonempty (RigidifiedIso
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ (a * b)) L)
      (RigidifiedLineBundle.tensorProduct
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ a) L)
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ b) L))) := by
  let := GrpObj.ofRepresentableBy P (F ⋙ forget₂ CommGrpCat GrpCat) hP
  intro a b
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [← RigidifiedLineBundleClass.mk_mul_mk, mk_pullback_eq_classHom hP incl L hL,
    mk_pullback_eq_classHom hP incl L hL, mk_pullback_eq_classHom hP incl L hL, map_mul]

/-- The family at the inverse parameter is the dual rigidified line bundle. -/
theorem nonempty_rigidifiedIso_pullback_inv_of_mk_eq {T : Over S} :
    letI := GrpObj.ofRepresentableBy P (F ⋙ forget₂ CommGrpCat GrpCat) hP
    ∀ a : T ⟶ P, Nonempty (RigidifiedIso
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ a⁻¹) L)
      (RigidifiedLineBundle.dual
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ a) L))) := by
  let := GrpObj.ofRepresentableBy P (F ⋙ forget₂ CommGrpCat GrpCat) hP
  intro a
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  rw [← RigidifiedLineBundleClass.inv_mk, mk_pullback_eq_classHom hP incl L hL,
    mk_pullback_eq_classHom hP incl L hL, _root_.map_inv]

end

end CategoryTheory.Functor.RepresentableBy
