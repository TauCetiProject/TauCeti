/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.FrobeniusReciprocity

/-!
# Induction from the whole group

For a continuous representation `ρ` of a locally compact group `Γ` on `U`, continuous induction
from `H = Γ` returns `ρ`: evaluation at `1` is an isomorphism of continuous representations
`Ind_Γ^Γ (Res ρ) ≅ ρ`, and as a map of topological modules it is a homeomorphism from the induced
module, with the compact-open topology, onto `U`, with inverse `u ↦ (x ↦ ρ(x) u)`. The inverse is
the coinduction form of Frobenius reciprocity `TauCeti.ContinuousRep.resIndHomEquiv` applied to the
identity of the restriction.

The restriction is along the inclusion `TauCeti.ContinuousMonoidHom.subgroupSubtype ⊤` of the top
subgroup, so that `Ind_Γ^Γ` is literally `TauCeti.ContinuousRep.ind ⊤`.

## Main definitions

* `TauCeti.ContinuousRep.indTopIso`: the isomorphism `Ind_Γ^Γ (Res ρ) ≅ ρ`, evaluation at `1`.

## Main results

* `TauCeti.ContinuousRep.indTopIso_apply`: `indTopIso ρ f = f 1`.
* `TauCeti.ContinuousRep.indTopIso_symm_apply`: the inverse is `resIndHomEquiv (Hom.id _)`.
* `TauCeti.ContinuousRep.indTopIso_symm_apply_apply`: the inverse sends `u` to `x ↦ ρ x u`.
-/

public section

namespace TauCeti

namespace ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [Ring A] [TopologicalSpace A] [AddCommGroup U] [Module A U]
  [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul A U]

omit [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] in
/-- An element `f` of the module induced from `Γ` to `Γ` is determined by `f 1`:
`f x = ρ x (f 1)`. -/
private theorem indV_top_apply (ρ : ContinuousRep Γ A U)
    (f : indV ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤))) (x : Γ) :
    (f : C(Γ, U)) x = ρ x ((f : C(Γ, U)) 1) := by
  simpa using (mem_indV _).1 f.property ⟨x, Subgroup.mem_top x⟩ 1

/-- **Induction from the whole group.** Evaluation at `1` is an isomorphism of continuous
representations from `Ind_Γ^Γ` of the restriction of `ρ` to the top subgroup onto `ρ`; its inverse
sends `u` to the orbit map `x ↦ ρ x u`. -/
noncomputable def indTopIso (ρ : ContinuousRep Γ A U) :
    Iso (ind ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤))) ρ where
  toFun f := (f : C(Γ, U)) 1
  invFun := resIndHomEquiv (Hom.id _)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv f := Subtype.ext <| ContinuousMap.ext fun x => by
    simp [indV_top_apply ρ f x]
  right_inv _ := by simp
  isIntertwining' g := LinearMap.ext fun f => by
    simp [indV_top_apply ρ f g]
  continuous_toFun := (continuous_eval_const (1 : Γ)).comp continuous_subtypeVal
  continuous_invFun := map_continuous (resIndHomEquiv (Hom.id _))

/-- **Evaluation at `1`**: `indTopIso ρ` sends `f` to `f 1`. -/
@[simp]
theorem indTopIso_apply (ρ : ContinuousRep Γ A U)
    (f : indV ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤))) :
    indTopIso ρ f = (f : C(Γ, U)) 1 :=
  (rfl)

/-- The inverse of `indTopIso ρ` is Frobenius reciprocity `resIndHomEquiv` applied to the
identity of the restriction. -/
theorem indTopIso_symm_apply (ρ : ContinuousRep Γ A U) (u : U) :
    (indTopIso ρ).symm u = resIndHomEquiv (Hom.id _) u :=
  -- This is the `invFun` field, but `Iso.symm` is not exposed outside its module, so `rfl` fails;
  -- compare both sides under the injective forward map, using the `right_inv` field.
  (indTopIso ρ).injective <| ((indTopIso ρ).apply_symm_apply u).trans
    ((indTopIso ρ).right_inv u).symm

/-- **The inverse of `indTopIso`** sends `u` to the orbit map `x ↦ ρ x u`. -/
@[simp]
theorem indTopIso_symm_apply_apply (ρ : ContinuousRep Γ A U) (u : U) (x : Γ) :
    ((indTopIso ρ).symm u : C(Γ, U)) x = ρ x u := by
  rw [indTopIso_symm_apply, resIndHomEquiv_apply_apply_apply, Hom.id_apply]

end ContinuousRep

end TauCeti
