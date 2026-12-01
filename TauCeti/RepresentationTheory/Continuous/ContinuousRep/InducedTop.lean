/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

/-!
# Induction from the whole group

For a continuous representation `ρ` of a locally compact group `Γ` on `U`, continuous induction
from `H = Γ` returns `ρ`: evaluation at `1` is an isomorphism of continuous representations
`Ind_Γ^Γ (Res ρ) ≅ ρ`, and as a map of topological modules it is a homeomorphism from the induced
module, with the compact-open topology, onto `U`, with inverse `u ↦ (x ↦ ρ(x) u)`. These are the
two `H = Γ` checks of ArithmeticGaloisRepresentations §1.3, continuous induction and the topology
of the induced module.

The restriction is along the inclusion `TauCeti.ContinuousMonoidHom.subgroupSubtype ⊤` of the top
subgroup, so that `Ind_Γ^Γ` is literally `TauCeti.ContinuousRep.ind ⊤`.

## Main definitions

* `TauCeti.ContinuousRep.indTopIso`: the isomorphism `Ind_Γ^Γ (Res ρ) ≅ ρ`, evaluation at `1`.

## Main results

* `TauCeti.ContinuousRep.indTopIso_apply`: `indTopIso ρ f = f 1`.
* `TauCeti.ContinuousRep.indTopIso_symm_apply_apply`: the inverse sends `u` to `x ↦ ρ x u`.
-/

public section

namespace TauCeti

namespace ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [Ring A] [TopologicalSpace A] [AddCommGroup U] [Module A U]
  [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul A U]

/-- The orbit map `x ↦ ρ x u` of `u` as an element of the module induced from `Γ` to `Γ`. -/
private def indTopOrbit (ρ : ContinuousRep Γ A U) (u : U) :
    indV ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤)) :=
  ⟨⟨fun x => ρ x u, ρ.continuous_orbit u⟩, (mem_indV _).2 fun h x => by
    simp [ContinuousMap.coe_mk, map_mul, mul_apply_eq_comp]⟩

/-- **Induction from the whole group.** Evaluation at `1` is an isomorphism of continuous
representations from `Ind_Γ^Γ` of the restriction of `ρ` to the top subgroup onto `ρ`; its inverse
sends `u` to the orbit map `x ↦ ρ x u`. -/
noncomputable def indTopIso (ρ : ContinuousRep Γ A U) :
    Iso (ind ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤))) ρ where
  toFun f := (f : C(Γ, U)) 1
  invFun := indTopOrbit ρ
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv f := Subtype.ext <| ContinuousMap.ext fun x => by
    have h := (mem_indV _).1 f.property ⟨x, Subgroup.mem_top x⟩ 1
    simp only [mul_one, res_apply, ContinuousMonoidHom.subgroupSubtype_apply] at h
    exact h.symm
  right_inv u := by
    simp [indTopOrbit]
  isIntertwining' g := LinearMap.ext fun f => by
    have h := (mem_indV _).1 f.property ⟨g, Subgroup.mem_top g⟩ 1
    simp only [mul_one, res_apply, ContinuousMonoidHom.subgroupSubtype_apply] at h
    simp [h]
  continuous_toFun := (continuous_eval_const (1 : Γ)).comp continuous_subtypeVal
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    exact (ContinuousMap.curry ⟨fun p : U × Γ => ρ p.2 p.1,
      ρ.continuous_action.comp continuous_swap⟩).continuous

@[simp]
theorem indTopIso_apply (ρ : ContinuousRep Γ A U)
    (f : indV ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤))) :
    indTopIso ρ f = (f : C(Γ, U)) 1 :=
  (rfl)

@[simp]
theorem indTopIso_symm_apply_apply (ρ : ContinuousRep Γ A U) (u : U) (x : Γ) :
    ((indTopIso ρ).symm u : C(Γ, U)) x = ρ x u := by
  have h : (indTopIso ρ).symm u = indTopOrbit ρ u := by
    apply EquivLike.injective (indTopIso ρ)
    rw [Iso.apply_symm_apply, indTopIso_apply]
    simp [indTopOrbit]
  rw [h]
  rfl

end ContinuousRep

end TauCeti
