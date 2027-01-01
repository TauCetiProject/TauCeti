/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.LocallyConstantCocycles
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.BaseChange
import TauCeti.CategoryTheory.Subfunctor.Iso

/-!
# Base change of the functor of crossed cocycles

Let a monoid `Γ` act on an affine group `Spec H` over `k`, and let `K` be a `k`-algebra. The points
of the base change of `Spec H` to `K` with values in a `K`-algebra `A` are the points of `Spec H`
with values in `A`, regarded as a `k`-algebra. So the functor of crossed cocycles of `Γ` with values
in the base change is the functor of crossed cocycles with values in `Spec H`, restricted to
`K`-algebras. If `Γ` has a topology, then the locally constant crossed cocycles correspond.

In particular, a scheme over `k` that represents the crossed cocycles of `Γ` with values in `Spec H`
represents, after base change to `K`, those with values in the base change of `Spec H`.

## Main definitions

* `TauCeti.CommHopfAlgCat.cocycleFunctorBaseChangeIso`: the comparison for all crossed cocycles.
* `TauCeti.CommHopfAlgCat.locallyConstantCocyclesBaseChangeIso`: the comparison for the locally
  constant crossed cocycles.

## Main results

* `TauCeti.CommHopfAlgCat.cocycleFunctorBaseChangeIso_hom_app_smul`: the comparison is equivariant
  for gauge.
-/

public section

open CategoryTheory

universe u v w w' x

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] (K : Type x) [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{max x v} k} {Γ : Type w} [Monoid Γ] (ρ : Γ →* Aut H)

/-- The values of `TauCeti.CommHopfAlgCat.baseChangeCocycleEquiv` for the restriction of scalars of
a `K`-algebra `A`, in terms of the bundled comparison of points. -/
private theorem baseChangeCocycleEquiv_symm_apply_eq {A : CommAlgCat.{w'} K}
    (c : CrossedCocycle ((pointsAction (baseChangeAction K ρ) A).comp (.id Γ))) (γ : Γ) :
    letI : Algebra k A := Algebra.compHom A (algebraMap k K)
    letI : IsScalarTower k K A := .of_algebraMap_eq' rfl
    (baseChangeCocycleEquiv K A ρ (.id Γ)).symm c γ = baseChangePointsMulEquiv A H (c γ) := by
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := .of_algebraMap_eq' rfl
  rw [baseChangeCocycleEquiv_symm_apply]
  exact A.algHomBaseChangePointsMulEquiv_symm_apply H (c γ)

/-- **Base change of the functor of crossed cocycles.** The crossed cocycles with values in the base
change of an affine group to `K`, on `K`-algebras, are those with values in the group itself, on the
same algebras regarded as `k`-algebras. For one algebra this is the inverse of
`TauCeti.CommHopfAlgCat.baseChangeCocycleEquiv`. -/
noncomputable def cocycleFunctorBaseChangeIso :
    cocycleFunctor.{x, max x v, w, w'} (baseChangeAction K ρ) ≅
      _root_.CommAlgCat.restrictScalars (algebraMap k K) ⋙ cocycleFunctor ρ :=
  NatIso.ofComponents
    -- `baseChangeCocycleEquiv` is stated for a monoid that acts through `Γ`. Here this monoid is
    -- `Γ` itself, and an action composed with `.id Γ` is by definition the action.
    (fun A ↦
      letI : Algebra k A := Algebra.compHom A (algebraMap k K)
      letI : IsScalarTower k K A := .of_algebraMap_eq' rfl
      (baseChangeCocycleEquiv K A ρ (.id Γ)).symm.toIso)
    fun {A B} f ↦ ConcreteCategory.hom_ext _ _
      fun (c : CrossedCocycle (pointsAction (baseChangeAction K ρ) A)) ↦
        CrossedCocycle.ext (α := pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj
          (algebraMap k K) B)) fun γ ↦
          -- Both sides are the image under `f` of the point of `Spec H` given by `c γ`. By
          -- definition, `cocycleFunctor` acts on morphisms by `CrossedCocycle.map`.
          (baseChangeCocycleEquiv_symm_apply_eq K ρ _ γ).trans <|
            (congrArg _ (CrossedCocycle.map_apply _ _ c γ)).trans <|
              (baseChangePointsMulEquiv_mapValue H f (c γ)).trans <|
                ((CrossedCocycle.map_apply _ _ _ γ).trans
                  (congrArg _ (baseChangeCocycleEquiv_symm_apply_eq K ρ c γ))).symm

/-- The comparison restricts the values of a crossed cocycle along `h ↦ 1 ⊗ h`. -/
-- `simp↓`: otherwise `CategoryTheory.Functor.comp_obj` first rewrites a type on the left.
@[simp↓]
theorem cocycleFunctorBaseChangeIso_hom_app_apply {A : CommAlgCat.{w'} K}
    (c : CrossedCocycle (pointsAction (baseChangeAction K ρ) A)) (γ : Γ) :
    DFunLike.coe (F := CrossedCocycle
        (pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj (algebraMap k K) A)))
      ((cocycleFunctorBaseChangeIso K ρ).hom.app A c) γ = baseChangePointsMulEquiv A H (c γ) :=
  -- By definition, the component at `A` is the inverse of `baseChangeCocycleEquiv`.
  baseChangeCocycleEquiv_symm_apply_eq K ρ c γ

/-- The inverse of the comparison extends the values of a crossed cocycle to `K`-algebra
homomorphisms on the base change. -/
-- `simp↓`: otherwise `CategoryTheory.Functor.comp_obj` first rewrites a type on the left.
@[simp↓]
theorem cocycleFunctorBaseChangeIso_inv_app_apply {A : CommAlgCat.{w'} K}
    (c : CrossedCocycle
      (pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj (algebraMap k K) A))) (γ : Γ) :
    DFunLike.coe (F := CrossedCocycle (pointsAction (baseChangeAction K ρ) A))
      ((cocycleFunctorBaseChangeIso K ρ).inv.app A c) γ =
        (baseChangePointsMulEquiv A H).symm (c γ) := by
  refine (MulEquiv.eq_symm_apply _).2 <|
    (cocycleFunctorBaseChangeIso_hom_app_apply K ρ _ γ).symm.trans ?_
  exact congrArg (fun c ↦ DFunLike.coe (F := CrossedCocycle
      (pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj (algebraMap k K) A))) c γ)
    (ConcreteCategory.congr_hom ((cocycleFunctorBaseChangeIso K ρ).inv_hom_id_app A) c)

/-- The comparison is equivariant for gauge: a point `g` of the base change acts on the values of
the comparison as the point of `Spec H` given by `g`. -/
-- `simp↓`: otherwise `CategoryTheory.Functor.comp_obj` first rewrites a type on the left.
@[simp↓]
theorem cocycleFunctorBaseChangeIso_hom_app_smul {A : CommAlgCat.{w'} K}
    (g : WithConv (baseChange (K := K) H →ₐ[K] A))
    (c : CrossedCocycle (pointsAction (baseChangeAction K ρ) A)) :
    (cocycleFunctorBaseChangeIso K ρ).hom.app A (g • c) =
      HSMul.hSMul (β := CrossedCocycle
          (pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj (algebraMap k K) A)))
        (baseChangePointsMulEquiv A H g) ((cocycleFunctorBaseChangeIso K ρ).hom.app A c) := by
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := .of_algebraMap_eq' rfl
  -- By definition, the component at `A` is the inverse of `baseChangeCocycleEquiv`.
  refine (Equiv.symm_apply_eq (baseChangeCocycleEquiv K A ρ (.id Γ))).2 <|
    .trans ?_ (baseChangeCocycleEquiv_smul ρ (.id Γ) (baseChangePointsMulEquiv A H g) _).symm
  rw [← A.algHomBaseChangePointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]
  exact congrArg (g • ·) ((Equiv.symm_apply_eq (baseChangeCocycleEquiv K A ρ (.id Γ))).1 rfl)

variable [TopologicalSpace Γ]

/-- **Base change of the functor of locally constant crossed cocycles.** This is
`TauCeti.CommHopfAlgCat.cocycleFunctorBaseChangeIso` on the locally constant crossed cocycles. -/
noncomputable def locallyConstantCocyclesBaseChangeIso :
    (locallyConstantCocycles.{x, max x v, w, w'} (baseChangeAction K ρ)).toFunctor ≅
      _root_.CommAlgCat.restrictScalars (algebraMap k K) ⋙
        (locallyConstantCocycles ρ).toFunctor :=
  Subfunctor.compIso (cocycleFunctorBaseChangeIso K ρ) _ _
    fun A (c : CrossedCocycle (pointsAction (baseChangeAction K ρ) A)) ↦ by
      -- The values of the two cocycles correspond under a bijection of the groups of points.
      have hc : _ = baseChangePointsMulEquiv A H ∘ c :=
        funext (cocycleFunctorBaseChangeIso_hom_app_apply K ρ c)
      refine mem_locallyConstantCocycles_iff.trans <| Iff.trans ?_
        mem_locallyConstantCocycles_iff.symm
      exact ⟨fun h ↦ hc ▸ h.comp (baseChangePointsMulEquiv A H), fun h ↦ .desc _ _ (hc ▸ h)
        (baseChangePointsMulEquiv A H).injective⟩

/-- On underlying crossed cocycles, the comparison of the locally constant crossed cocycles is that
of all crossed cocycles. -/
-- `simp↓`: otherwise `CategoryTheory.Subfunctor.toFunctor_obj` first rewrites a type on the left.
@[simp↓]
theorem coe_locallyConstantCocyclesBaseChangeIso_hom_app_apply {A : CommAlgCat.{w'} K}
    (c : (locallyConstantCocycles (baseChangeAction K ρ)).toFunctor.obj A) :
    ((locallyConstantCocyclesBaseChangeIso K ρ).hom.app A c).val =
      (cocycleFunctorBaseChangeIso K ρ).hom.app A c.val :=
  Subfunctor.compIso_hom_app_val _ _ _ _ A c

/-- On underlying crossed cocycles, the inverse of the comparison of the locally constant crossed
cocycles is that of all crossed cocycles. -/
-- `simp↓`: otherwise `CategoryTheory.Subfunctor.toFunctor_obj` first rewrites a type on the left.
@[simp↓]
theorem coe_locallyConstantCocyclesBaseChangeIso_inv_app_apply {A : CommAlgCat.{w'} K}
    (c : (_root_.CommAlgCat.restrictScalars (algebraMap k K) ⋙
      (locallyConstantCocycles ρ).toFunctor).obj A) :
    ((locallyConstantCocyclesBaseChangeIso K ρ).inv.app A c).val =
      (cocycleFunctorBaseChangeIso K ρ).inv.app A c.val :=
  Subfunctor.compIso_inv_app_val _ _ _ _ A c

end TauCeti.CommHopfAlgCat
