/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.Grp.FunctorTensor

/-!
# Tensoring with a point of a functor to abelian groups

A point `β : ℤ[pt] ⟶ T` of a functor `T : D ⥤ AddCommGrpCat`, with `ℤ[pt]` the free abelian functor
on the constant functor `PUnit`, is a compatible family of elements `β(pt) ∈ T.obj d`. This file
specializes `CategoryTheory.tensorSectionNatTrans` to such families.

## Main definitions

* `CategoryTheory.tensorPointNatTrans`: the natural map `S ⟶ S ⊗ T`, `s ↦ s ⊗ₜ β(pt)`, of a point
  `β : ℤ[pt] ⟶ T`.

## Main results

* `CategoryTheory.map_app_freeMk_punit`: the elements `β(pt)` are compatible.
* `CategoryTheory.tensorPointNatTrans_app_app_apply`: evaluation on elements.
* `CategoryTheory.tensorPointNatTrans_add`, `CategoryTheory.tensorPointNatTrans_app_eq_comp`,
  `CategoryTheory.whiskerLeft_tensorPointNatTrans_app`: additivity in the point, factorization
  through `S ⊗ ℤ[pt]`, and restriction along a functor.

## Provenance

`tensorPointNatTrans` is adapted from `New.Variety.tensorPoint` in
`src/Lib/Cohomology/TorsionTheories.lean` of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6` (Apache 2.0), which descends from `grh-lean` (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

universe w u' v'

namespace CategoryTheory

variable {D : Type u'} [Category.{v'} D] {T : D ⥤ AddCommGrpCat.{w}}

/-- A point `β : ℤ[pt] ⟶ T` gives a compatible family of elements `β(pt) ∈ T.obj d`. -/
theorem map_app_freeMk_punit (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    {c d : D} (f : c ⟶ d) :
    T.map f (β.app c (AddCommGrpCat.freeMk PUnit.unit)) =
      β.app d (AddCommGrpCat.freeMk PUnit.unit) := by
  rw [← NatTrans.naturality_apply β f, Functor.comp_map, AddCommGrpCat.free_map_apply]
  exact congrArg (fun x ↦ β.app d (AddCommGrpCat.freeMk x))
    (Subsingleton.elim (α := PUnit.{w + 1}) _ _)

/-- Given a point `β : ℤ[pt] ⟶ T`, the natural transformation `S ⟶ S ⊗ T`, `s ↦ s ⊗ₜ β(pt)`. -/
noncomputable def tensorPointNatTrans
    (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T) :
    𝟭 (D ⥤ AddCommGrpCat.{w}) ⟶ (objectwiseTensor D).flip.obj T :=
  tensorSectionNatTrans (fun d ↦ β.app d (AddCommGrpCat.freeMk PUnit.unit))
    (map_app_freeMk_punit β)

/-- Evaluation of `tensorPointNatTrans β` on an element `s : S.obj d`. -/
-- As in `tensorSectionNatTrans_app_app_apply`, the `show` puts the implicit domain and codomain
-- in `simp`-normal form.
@[simp]
theorem tensorPointNatTrans_app_app_apply
    (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    (S : D ⥤ AddCommGrpCat.{w}) (d : D) (s : S.obj d) :
    (show S.obj d ⟶ (((objectwiseTensor D).obj S).obj T).obj d from
      ((tensorPointNatTrans β).app S).app d) s =
      (s ⊗ₜ[ℤ] β.app d (AddCommGrpCat.freeMk PUnit.unit) : S.obj d ⊗[ℤ] T.obj d) :=
  tensorSectionNatTrans_app_app_apply _ (map_app_freeMk_punit β) S d s

/-- `tensorPointNatTrans` is additive in the point. -/
theorem tensorPointNatTrans_add
    (β β' : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    (S : D ⥤ AddCommGrpCat.{w}) :
    (tensorPointNatTrans (β + β')).app S =
      (tensorPointNatTrans β).app S + (tensorPointNatTrans β').app S := by
  refine NatTrans.ext (funext fun d ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_))
  rw [NatTrans.app_add, AddCommGrpCat.hom_add_apply, tensorPointNatTrans_app_app_apply,
    tensorPointNatTrans_app_app_apply, tensorPointNatTrans_app_app_apply, NatTrans.app_add,
    AddCommGrpCat.hom_add_apply, TensorProduct.tmul_add]
  -- both sides are `s ⊗ₜ β(pt) + s ⊗ₜ β'(pt)`, with `s` read in `(𝟭 _).obj S` or `S`
  rfl

/-- `s ↦ s ⊗ₜ β(pt)` is `s ↦ s ⊗ₜ pt` followed by `S ⊗ β`. -/
theorem tensorPointNatTrans_app_eq_comp
    (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    (S : D ⥤ AddCommGrpCat.{w}) :
    (tensorPointNatTrans β).app S =
      (tensorPointNatTrans (𝟙 ((Functor.const D).obj PUnit.{w + 1} ⋙
        AddCommGrpCat.free))).app S ≫ ((objectwiseTensor D).obj S).map β := by
  refine NatTrans.ext (funext fun d ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_))
  rw [NatTrans.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    tensorPointNatTrans_app_app_apply, tensorPointNatTrans_app_app_apply,
    objectwiseTensor.obj_map_app_tmul]
  -- `(𝟙 _).app d` applied to `freeMk PUnit.unit` is `freeMk PUnit.unit` by definition
  rfl

/-- Restricting `s ↦ s ⊗ₜ β(pt)` along `ψ` is `s ↦ s ⊗ₜ (ψ.whiskerLeft β)(pt)`. -/
theorem whiskerLeft_tensorPointNatTrans_app {E : Type*} [Category* E] (ψ : E ⥤ D)
    (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    (S : D ⥤ AddCommGrpCat.{w}) :
    ψ.whiskerLeft ((tensorPointNatTrans β).app S) =
      (tensorPointNatTrans (ψ.whiskerLeft β)).app (ψ ⋙ S) := by
  refine NatTrans.ext (funext fun e ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_))
  rw [Functor.whiskerLeft_app]
  -- the two evaluations agree because `(ψ.whiskerLeft β).app e` is `β.app (ψ.obj e)`
  -- (`Functor.whiskerLeft_app`) and `(ψ ⋙ S).obj e` is `S.obj (ψ.obj e)` (`Functor.comp_obj`),
  -- both by definition
  exact (tensorPointNatTrans_app_app_apply β S (ψ.obj e) s).trans
    (tensorPointNatTrans_app_app_apply (ψ.whiskerLeft β) (ψ ⋙ S) e s).symm

end CategoryTheory
