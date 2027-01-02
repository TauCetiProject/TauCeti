/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Base change of group-valued point presheaves

The point presheaf of a base-changed Hopf algebra is the original point presheaf restricted to
algebras over the new base. Its components are the scalar-extension equivalences on points.

Let a monoid act on the Hopf algebra, and so on the base change
(`TauCeti.CommHopfAlgCat.baseChangeAction`). The scalar-extension equivalences on points are
equivariant, so the crossed cocycles with values in the points of the two groups correspond
(`TauCeti.CommHopfAlgCat.baseChangeCocycleEquiv`).
-/

public section

open CategoryTheory

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type w} [CommRing R] (H : CommHopfAlgCat.{max u v} R)
  (K : Type u) [CommRing K] [Algebra R K]

/-- The point presheaf of the base-changed group is naturally the original point presheaf
restricted to algebras over the new base. -/
noncomputable def pointsGroupPresheafBaseChangeIso :
    (CommAlgCat.restrictScalars.{max u v} (algebraMap R K)).op.op ⋙
        HopfAlgebra.pointsGroupPresheaf H ≅
      HopfAlgebra.pointsGroupPresheaf (baseChange (K := K) H) :=
  (NatIso.ofComponents
    (fun A ↦ (baseChangePointsMulEquiv (K := K) A.unop.unop H).toGrpIso)
    (fun {A B} f ↦ by
      ext g
      exact baseChangePointsMulEquiv_mapValue H f.unop.unop g)).symm

-- The component equations are used explicitly because simp first normalizes the source
-- and target types of the group homomorphisms.

/-- The point-presheaf comparison extends a restricted point to the new base ring. -/
theorem pointsGroupPresheafBaseChangeIso_hom_app_apply (A : (CommAlgCat.{max u v} K)ᵒᵖᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H)
      (CommAlgCat.restrictScalarsObj (algebraMap R K) A.unop.unop)) :
    (H.pointsGroupPresheafBaseChangeIso K).hom.app A g =
      (baseChangePointsMulEquiv (K := K) A.unop.unop H).symm g :=
  (rfl)

/-- The inverse point-presheaf comparison restricts a point to the original base ring. -/
theorem pointsGroupPresheafBaseChangeIso_inv_app_apply (A : (CommAlgCat.{max u v} K)ᵒᵖᵒᵖ)
    (g : HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A.unop.unop) :
    (H.pointsGroupPresheafBaseChangeIso K).inv.app A g =
      baseChangePointsMulEquiv (K := K) A.unop.unop H g :=
  (rfl)

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

open WithConv
open scoped TensorProduct

section Action

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {H : _root_.CommHopfAlgCat R}
  {Θ : Type*} [Monoid Θ]

variable {A : Type*} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

/-- The scalar extension of points, `AlgHom.baseChangePointsMulEquiv`, is equivariant. -/
theorem algHomBaseChangePointsMulEquiv_pointsAction (ρ : Θ →* Aut H) (θ : Θ)
    (x : WithConv (H →ₐ[R] A)) :
    AlgHom.baseChangePointsMulEquiv (K := K) (pointsAction ρ A θ x) =
      pointsAction (baseChangeAction K ρ) A θ (AlgHom.baseChangePointsMulEquiv x) := by
  rw [pointsAction_apply, pointsAction_apply, BialgHom.baseChangePointsMulEquiv_mapDomain]
  simp

/-- The base change of base-valued points, `AlgHom.pointsBaseChange`, is equivariant. -/
theorem pointsBaseChange_pointsAction (ρ : Θ →* Aut H) (θ : Θ) (x : WithConv (H →ₐ[R] R)) :
    AlgHom.pointsBaseChange K (pointsAction ρ R θ x) =
      pointsAction (baseChangeAction K ρ) K θ (AlgHom.pointsBaseChange K x) := by
  rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
    mapValue_pointsAction, MulEquiv.coe_toMonoidHom, algHomBaseChangePointsMulEquiv_pointsAction]

variable (K A) in
/-- The crossed cocycles with values in the `A`-points of the group of `H` are the crossed cocycles
with values in the `A`-points of its base change to `K`, for a `K`-algebra `A`. -/
noncomputable def baseChangeCocycleEquiv (ρ : Θ →* Aut H) {Γ : Type*} [Monoid Γ] (η : Γ →* Θ) :
    CrossedCocycle ((pointsAction ρ A).comp η) ≃
      CrossedCocycle ((pointsAction (baseChangeAction K ρ) A).comp η) :=
  CrossedCocycle.mapEquiv AlgHom.baseChangePointsMulEquiv fun γ x ↦
    algHomBaseChangePointsMulEquiv_pointsAction ρ (η γ) x

/-- The values of the base change of a crossed cocycle. -/
@[simp]
theorem baseChangeCocycleEquiv_apply (ρ : Θ →* Aut H) {Γ : Type*} [Monoid Γ] (η : Γ →* Θ)
    (c : CrossedCocycle ((pointsAction ρ A).comp η)) (γ : Γ) :
    baseChangeCocycleEquiv K A ρ η c γ = AlgHom.baseChangePointsMulEquiv (c γ) :=
  CrossedCocycle.mapEquiv_apply _ _ c γ

/-- The base change of crossed cocycles commutes with gauge transformations. -/
@[simp]
theorem baseChangeCocycleEquiv_smul (ρ : Θ →* Aut H) {Γ : Type*} [Monoid Γ] (η : Γ →* Θ)
    (x : WithConv (H →ₐ[R] A)) (c : CrossedCocycle ((pointsAction ρ A).comp η)) :
    baseChangeCocycleEquiv K A ρ η (x • c) =
      AlgHom.baseChangePointsMulEquiv (K := K) x • baseChangeCocycleEquiv K A ρ η c :=
  CrossedCocycle.mapEquiv_smul _ _ x c

/-- The inverse restricts the values along `h ↦ 1 ⊗ h`. -/
@[simp]
theorem baseChangeCocycleEquiv_symm_apply (ρ : Θ →* Aut H) {Γ : Type*} [Monoid Γ] (η : Γ →* Θ)
    (c : CrossedCocycle ((pointsAction (baseChangeAction K ρ) A).comp η)) (γ : Γ) :
    (baseChangeCocycleEquiv K A ρ η).symm c γ = AlgHom.baseChangePointsMulEquiv.symm (c γ) :=
  CrossedCocycle.mapEquiv_symm_apply _ _ c γ

/-- The homomorphism to the semidirect product attached to the base change of a crossed cocycle:
the component in the group of points is the base change of the original one, and the component in
the acting group does not change. -/
theorem toSemidirectHom_baseChangeCocycleEquiv {Θ : Type*} [Group Θ] (ρ : Θ →* Aut H) {Γ : Type*}
    [Monoid Γ] (η : Γ →* Θ) (c : CrossedCocycle ((pointsAction ρ A).comp η)) (γ : Γ) :
    (baseChangeCocycleEquiv K A ρ η c).toSemidirectHom γ =
      ⟨AlgHom.baseChangePointsMulEquiv (c.toSemidirectHom γ).left, (c.toSemidirectHom γ).right⟩ :=
  SemidirectProduct.ext (by rw [CrossedCocycle.left_toSemidirectHom,
    CrossedCocycle.left_toSemidirectHom, baseChangeCocycleEquiv_apply]) (by simp)

end Action

end TauCeti.CommHopfAlgCat
